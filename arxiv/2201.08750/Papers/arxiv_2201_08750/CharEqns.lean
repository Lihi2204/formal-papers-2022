module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fausto Barbero and Fan Yang, "Characterizing counterfactuals and dependencies over causal and
generalized causal teams", arXiv:2201.08750v1 (2022-01-21), https://arxiv.org/abs/2201.08750.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
theorems, and proofs translated and formalized in Lean 4; no endorsement by the original authors or
copyright holders is implied. See README.md. -/

public import Papers.arxiv_2201_08750.CausalEquiv

/-!
# Characteristic Formulas `Φ^F`, Uniformity `unfCOV`, and Disjunction Properties

Formalizes Section 3.2 of the paper: characteristic formulas `Φ^F` (`phiEqns`) and their
correctness (`LEMPHIF`), the uniformity formula `unfCOV` (`LEMCHARCT`, `LEM_unf_ct`,
`LEMCTMODELS`), the disjunction property over generalized causal teams (`splitting_prop`), and
collapse of `∨` to `⋎` for causally incompatible formulas over causal teams (`LEMORCOLLAPSE`).

## Main declarations

- `Papers.arxiv_2201_08750.allAssignmentsList`, `Papers.arxiv_2201_08750.etaFormula`,
  `Papers.arxiv_2201_08750.xiFormula`, `Papers.arxiv_2201_08750.phiEqns` (`Φ^F`)
- `Papers.arxiv_2201_08750.modelsGCT_phiEqns`, `Papers.arxiv_2201_08750.modelsCT_phiEqns`
  (`LEMPHIF`)
- `Papers.arxiv_2201_08750.unfCOV`, `Papers.arxiv_2201_08750.isUniform_iff_modelsGCT_unfCOV`
  (`LEMCHARCT`), `Papers.arxiv_2201_08750.modelsCT_unfCOV` (`LEM_unf_ct`)
- `Papers.arxiv_2201_08750.FormulaCO.semEntailsCT_iff_unfCOV`,
  `Papers.arxiv_2201_08750.FormulaCOV.semEntailsCT_iff_unfCOV`,
  `Papers.arxiv_2201_08750.FormulaCOD.semEntailsCT_iff_unfCOV` (`LEMCTMODELS`)
- `Papers.arxiv_2201_08750.FormulaCOV.splitting_prop` (`splitting_prop`)
- `Papers.arxiv_2201_08750.FormulaCOV.CausallyIncompatible`,
  `Papers.arxiv_2201_08750.FormulaCOV.modelsCT_bigOr_iff_bigVvee_of_pairwise` (`LEMORCOLLAPSE`)

## Source correspondence

- `BarberoYang.tex` (`arXiv:2201.08750v1`):
  - Section 3.2: `phiEqns` (`Φ^F`), Theorem , Corollaries  &
    , Lemma , Theorem , Lemma
    , and failure of global disjunction collapse on generalized causal teams.

## Formalization Notes

None in Section 3.2.
-/

@[expose] public section

open Relation

namespace Papers.arxiv_2201_08750

universe u v

section CharEqns
variable {sig : CausalSignature.{u, v}}

/-! ### Characteristic Formulas `Φ^F` and `LEMPHIF` -/

/-- List enumerating all assignments over `sig`. -/
noncomputable def allAssignmentsList (sig : CausalSignature.{u, v}) : List (Assignment sig) := by
  classical
  exact (Finset.univ : Finset (Assignment sig)).toList

@[simp] theorem mem_allAssignmentsList (s : Assignment sig) : s ∈ allAssignmentsList sig := by
  classical
  rw [allAssignmentsList, Finset.mem_toList]
  exact Finset.mem_univ s

/-- List enumerating variables in `F.endo \ F.conVars`. -/
noncomputable def endoNonConList (F : CausalEqns sig) : List sig.Dom := by
  classical
  exact (Finset.univ : Finset sig.Dom).toList.filter fun V ↦ V ∈ F.endo \ F.conVars

@[simp] theorem mem_endoNonConList {F : CausalEqns sig} {V : sig.Dom} :
    V ∈ endoNonConList F ↔ V ∈ F.endo \ F.conVars := by
  classical
  simp only [endoNonConList, List.mem_filter, Finset.mem_toList, Finset.mem_univ,
    decide_eq_true_eq, true_and]

/-- List enumerating variables outside `F.endo \ F.conVars`. -/
noncomputable def nonEndoNonConList (F : CausalEqns sig) : List sig.Dom := by
  classical
  exact (Finset.univ : Finset sig.Dom).toList.filter fun V ↦ V ∉ F.endo \ F.conVars

@[simp] theorem mem_nonEndoNonConList {F : CausalEqns sig} {V : sig.Dom} :
    V ∈ nonEndoNonConList F ↔ V ∉ F.endo \ F.conVars := by
  classical
  simp only [nonEndoNonConList, List.mem_filter, Finset.mem_toList, Finset.mem_univ,
    decide_eq_true_eq, true_and]

/-- All variables except `V` as a `Finset`. -/
noncomputable def domEraseFinset (sig : CausalSignature.{u, v}) (V : sig.Dom) : Finset sig.Dom := by
  classical
  exact Finset.univ.erase V

@[simp] theorem mem_domEraseFinset {V w : sig.Dom} :
    w ∈ domEraseFinset sig V ↔ w ≠ V := by
  classical
  simp [domEraseFinset]

/-- Formula `η_σ(V)` prescribing that `V` follows structural law `F.fn V` under full
interventions on `Dom \ {V}`. -/
noncomputable def etaFormula (F : CausalEqns sig) (V : sig.Dom) : FormulaCO sig :=
  FormulaCO.bigAnd sig
    ((allAssignmentsList sig).map fun s ↦
      .cf (antOfFinset (domEraseFinset sig V) s) (.eq V (F.fn V s)))

/-- Formula `ξ_σ(V)` prescribing that variable `V` is unaffected by interventions on `Dom \ {V}`. -/
noncomputable def xiFormula (sig : CausalSignature.{u, v}) (V : sig.Dom) : FormulaCO sig :=
  FormulaCO.bigAnd sig
    ((Finset.univ : Finset (sig.Ran V)).toList.flatMap fun v ↦
      (allAssignmentsList sig).map fun s ↦
        FormulaCO.selImp (.eq V v) (.cf (antOfFinset (domEraseFinset sig V) s) (.eq V v)))

/-- The characteristic `CO`-formula `Φ^F` specifying `F` up to `~`-equivalence. -/
noncomputable def phiEqns (F : CausalEqns sig) : FormulaCO sig :=
  FormulaCO.and
    (FormulaCO.bigAnd sig ((endoNonConList F).map (etaFormula F)))
    (FormulaCO.bigAnd sig ((nonEndoNonConList F).map (xiFormula sig)))

private theorem interveneState_antOfFinset_erase_assign_of_mem {st : RecCausalState sig}
    {V : sig.Dom} {s : Assignment sig} (hV : V ∈ st.eqns.endo) :
    (interveneState (antOfFinset (domEraseFinset sig V) s) st).assign V = st.eqns.fn V s := by
  simp only [interveneState_assign]
  rw [interveneAssign_eq st.eqns st.isRec]
  have hnone : antToMap (antOfFinset (domEraseFinset sig V) s) V = none :=
    antToMap_antOfFinset_of_notMem (by simp)
  rw [hnone]
  dsimp only
  classical
  simp only [hV, ↓reduceIte]
  apply st.eqns.fn_dep
  intro p hp
  have hpne : p ≠ V := fun h ↦ st.eqns.self_not_mem_pa V (h ▸ hp)
  have hmem : p ∈ domEraseFinset sig V := mem_domEraseFinset.mpr hpne
  rw [interveneAssign_eq st.eqns st.isRec, antToMap_antOfFinset_of_mem hmem]

private theorem interveneState_antOfFinset_erase_assign_of_notMem {st : RecCausalState sig}
    {V : sig.Dom} {s : Assignment sig} (hV : V ∉ st.eqns.endo) :
    (interveneState (antOfFinset (domEraseFinset sig V) s) st).assign V = st.assign V := by
  simp only [interveneState_assign]
  rw [interveneAssign_eq st.eqns st.isRec]
  have hnone : antToMap (antOfFinset (domEraseFinset sig V) s) V = none :=
    antToMap_antOfFinset_of_notMem (by simp)
  rw [hnone]
  dsimp only
  classical
  simp [hV]

private theorem modelsGCT_singleton_etaFormula {F : CausalEqns sig} {V : sig.Dom}
    {st : RecCausalState sig} :
    (etaFormula F V).ModelsGCT {st} ↔
      ∀ s : Assignment sig,
        (V ∈ st.eqns.endo → st.eqns.fn V s = F.fn V s) ∧
        (V ∉ st.eqns.endo → st.assign V = F.fn V s) := by
  simp only [etaFormula, FormulaCO.modelsGCT_bigAnd, List.mem_map, mem_allAssignmentsList,
    true_and, forall_exists_index, forall_apply_eq_imp_iff, FormulaCO.modelsGCT_cf]
  constructor
  · intro h s
    have hs := h s (isConsistentAnt_antOfFinset _ _)
    simp only [FormulaCO.modelsGCT_eq, mem_interveneGenCausalTeam_iff, Set.mem_singleton_iff,
      exists_eq_left, forall_eq'] at hs
    exact ⟨fun hV ↦ (interveneState_antOfFinset_erase_assign_of_mem hV).symm.trans hs,
      fun hV ↦ (interveneState_antOfFinset_erase_assign_of_notMem hV).symm.trans hs⟩
  · intro h s _
    simp only [FormulaCO.modelsGCT_eq, mem_interveneGenCausalTeam_iff, Set.mem_singleton_iff,
      exists_eq_left, forall_eq']
    by_cases hV : V ∈ st.eqns.endo
    · exact (interveneState_antOfFinset_erase_assign_of_mem hV).trans ((h s).1 hV)
    · exact (interveneState_antOfFinset_erase_assign_of_notMem hV).trans ((h s).2 hV)

private theorem modelsGCT_singleton_xiFormula {V : sig.Dom} {st : RecCausalState sig} :
    (xiFormula sig V).ModelsGCT {st} ↔
      ∀ s : Assignment sig, V ∈ st.eqns.endo → st.eqns.fn V s = st.assign V := by
  simp only [xiFormula, FormulaCO.modelsGCT_bigAnd, List.mem_flatMap, Finset.mem_toList,
    Finset.mem_univ, List.mem_map, mem_allAssignmentsList, true_and, forall_exists_index]
  constructor
  · intro h s hV
    have hs := h _ (st.assign V) s rfl
    rw [FormulaCO.modelsGCT_selImp_iff_filter] at hs
    have hmem : st ∈ ({st} : GenCausalTeam sig).filterCO (.eq V (st.assign V)) := by
      simp [GenCausalTeam.mem_filterCO_iff]
    have hs' := hs (isConsistentAnt_antOfFinset _ _) (interveneState _ st)
      ⟨st, hmem, rfl⟩
    rw [interveneState_antOfFinset_erase_assign_of_mem hV] at hs'
    exact hs'
  · intro h _ v s rfl
    rw [FormulaCO.modelsGCT_selImp_iff_filter]
    simp only [FormulaCO.modelsGCT_cf, FormulaCO.modelsGCT_eq, mem_interveneGenCausalTeam_iff,
      GenCausalTeam.mem_filterCO_iff, Set.mem_singleton_iff]
    rintro _ _ ⟨st', ⟨rfl, hmod⟩, rfl⟩
    have hmod' : st'.assign V = v := hmod st' rfl
    by_cases hV : V ∈ st'.eqns.endo
    · rw [interveneState_antOfFinset_erase_assign_of_mem hV]
      exact (h s hV).trans hmod'
    · rw [interveneState_antOfFinset_erase_assign_of_notMem hV]
      exact hmod'

private theorem modelsGCT_singleton_phiEqns {F : CausalEqns sig} {st : RecCausalState sig} :
    (phiEqns F).ModelsGCT {st} ↔ st.eqns.Similar F := by
  simp only [phiEqns, FormulaCO.modelsGCT_and, FormulaCO.modelsGCT_bigAnd, List.mem_map,
    mem_endoNonConList, mem_nonEndoNonConList, forall_exists_index, and_imp]
  constructor
  · rintro ⟨hEta, hXi⟩
    have hSub1 : F.endo \ F.conVars ⊆ st.eqns.endo \ st.eqns.conVars := by
      intro V hV
      have he := modelsGCT_singleton_etaFormula.mp (hEta _ V hV rfl)
      have hnc : ¬ ∃ c : sig.Ran V, ∀ s, F.fn V s = c := fun ⟨c, hc⟩ ↦ hV.2 ⟨hV.1, c, hc⟩
      push Not at hnc
      obtain ⟨s₁, s₂, hs₀⟩ : ∃ s₁ s₂ : Assignment sig, F.fn V s₁ ≠ F.fn V s₂ := by
        let s₁ : Assignment sig := fun _ ↦ Classical.arbitrary _
        obtain ⟨s₂, hs₂⟩ := hnc (F.fn V s₁)
        exact ⟨s₁, s₂, fun heq ↦ hs₂ heq.symm⟩
      have hEndo : V ∈ st.eqns.endo := by
        by_contra hn
        exact hs₀ (((he s₁).2 hn).symm.trans ((he s₂).2 hn))
      refine ⟨hEndo, fun ⟨_, c, hconst⟩ ↦ ?_⟩
      have h1 := (he s₁).1 hEndo
      have h2 := (he s₂).1 hEndo
      rw [hconst s₁] at h1
      rw [hconst s₂] at h2
      exact hs₀ (h1.symm.trans h2)
    have hSub2 : st.eqns.endo \ st.eqns.conVars ⊆ F.endo \ F.conVars := by
      intro V hV
      by_contra hnot
      have hx := modelsGCT_singleton_xiFormula.mp (hXi _ V hnot rfl)
      exact hV.2 ⟨hV.1, st.assign V, fun s ↦ hx s hV.1⟩
    have hEq := Set.Subset.antisymm hSub2 hSub1
    refine ⟨hEq, fun V hV s ↦ ?_⟩
    have hVF : V ∈ F.endo \ F.conVars := hEq ▸ hV
    exact (modelsGCT_singleton_etaFormula.mp (hEta _ V hVF rfl) s).1 hV.1
  · intro hsim
    constructor
    · rintro _ V hV rfl
      rw [modelsGCT_singleton_etaFormula]
      intro s
      have hVG : V ∈ st.eqns.endo \ st.eqns.conVars := hsim.1.symm ▸ hV
      exact ⟨fun _ ↦ hsim.2 V hVG s, fun hn ↦ absurd hVG.1 hn⟩
    · rintro _ V hV rfl
      rw [modelsGCT_singleton_xiFormula]
      intro s hVG
      have hcon : V ∈ st.eqns.conVars := by
        by_contra hnc
        exact hV (hsim.1 ▸ ⟨hVG, hnc⟩)
      obtain ⟨_, c, hc⟩ := hcon
      exact (hc s).trans ((hc st.assign).symm.trans (st.compat V hVG).symm)

/-- Theorem `LEMPHIF` (i): `T ⊨^g Φ^F ↔ ∀ (s, G) ∈ T, G ~ F`. -/
theorem modelsGCT_phiEqns (T : GenCausalTeam sig) (F : CausalEqns sig) :
    (phiEqns F).ModelsGCT T ↔ ∀ st ∈ T, st.eqns.Similar F := by
  rw [FormulaCO.modelsGCT_iff_singleton]
  exact forall₂_congr fun _ _ ↦ modelsGCT_singleton_phiEqns

theorem modelsGCT_phiEqns_iff_slice (T : GenCausalTeam sig) (F : CausalEqns sig) :
    (phiEqns F).ModelsGCT T ↔ T.slice F = T := by
  rw [modelsGCT_phiEqns]
  constructor
  · intro h
    ext st
    exact ⟨fun hst ↦ hst.1, fun hst ↦ ⟨hst, h st hst⟩⟩
  · intro h st hst
    rw [← h] at hst
    exact hst.2

/-- Theorem `LEMPHIF` (ii): for a nonempty causal team `T = (T^-, G)`, `T ⊨^c Φ^F ↔ G ~ F`. -/
theorem modelsCT_phiEqns {t : Set (Assignment sig)} {hne : t.Nonempty}
    {G : CausalEqns sig} {hrec : G.IsRecursive} {hcomp : ∀ s ∈ t, G.Compatible s}
    (F : CausalEqns sig) :
    (phiEqns F).ModelsCT (CausalTeam.ofNonempty t hne G hrec hcomp) ↔ G.Similar F := by
  rw [FormulaCO.modelsCT_iff_modelsGCT_toGen, modelsGCT_phiEqns]
  constructor
  · intro h
    obtain ⟨s₀, hs₀⟩ := hne
    exact h ⟨s₀, G, hrec, hcomp s₀ hs₀⟩ (CausalTeam.mem_toGen_ofNonempty.mpr ⟨hs₀, rfl⟩)
  · intro h st hst
    rw [CausalTeam.mem_toGen_ofNonempty] at hst
    exact hst.2.symm ▸ h

/-! ### Uniformity Formula `unfCOV`, `LEMCHARCT`, `LEM_unf_ct`, `LEMCTMODELS` -/

/-- List enumerating all structural equation systems over `sig`. -/
noncomputable def causalEqnsList (sig : CausalSignature.{u, v}) : List (CausalEqns sig) :=
  (Finset.univ : Finset (CausalEqns sig)).toList

@[simp] theorem mem_causalEqnsList (F : CausalEqns sig) : F ∈ causalEqnsList sig := by
  rw [causalEqnsList, Finset.mem_toList]
  exact Finset.mem_univ F

/-- The `COv`-formula `⋎_{F ∈ FUN} Φ^F` characterizing uniform generalized causal teams. -/
noncomputable def unfCOV (sig : CausalSignature.{u, v}) : FormulaCOV sig :=
  FormulaCOV.bigVvee sig ((causalEqnsList sig).map fun F ↦ (phiEqns F).toCOV)

lemma unfCOV_def (sig : CausalSignature.{u, v}) :
    unfCOV sig = FormulaCOV.bigVvee sig ((causalEqnsList sig).map fun F ↦ (phiEqns F).toCOV) :=
  rfl

private theorem unfCOV_list_ne_nil (sig : CausalSignature.{u, v}) :
    ((causalEqnsList sig).map fun F ↦ (phiEqns F).toCOV) ≠ [] := by
  have hne : Nonempty (CausalEqns sig) :=
    ⟨⟨∅, fun _ ↦ ∅, fun _ h ↦ h, fun _ _ ↦ rfl, fun w _ ↦ Classical.arbitrary (sig.Ran w),
      fun _ _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩⟩
  simp only [causalEqnsList, ne_eq, List.map_eq_nil_iff, Finset.toList_eq_nil]
  exact Finset.univ_nonempty.ne_empty

/-- Corollary `LEMCHARCT`: `T ⊨^g ⋎_{F ∈ FUN} Φ^F ↔ T` is uniform. -/
theorem isUniform_iff_modelsGCT_unfCOV (T : GenCausalTeam sig) :
    T.IsUniform ↔ (unfCOV sig).ModelsGCT T := by
  rw [GenCausalTeam.isUniform_iff_exists_slice_eq, unfCOV_def,
    FormulaCOV.modelsGCT_bigVvee_of_ne_nil T (unfCOV_list_ne_nil sig)]
  simp only [List.mem_map, mem_causalEqnsList, true_and, exists_exists_eq_and,
    FormulaCO.modelsGCT_toCOV, modelsGCT_phiEqns_iff_slice]

/-- Corollary `LEM_unf_ct`: `⊨^c ⋎_{F ∈ FUN} Φ^F`. -/
theorem modelsCT_unfCOV (T : CausalTeam sig) : (unfCOV sig).ModelsCT T := by
  rw [FormulaCOV.modelsCT_iff_modelsGCT_toGen, ← isUniform_iff_modelsGCT_unfCOV]
  exact GenCausalTeam.isUniform_toGen T

/-- Every uniform generalized causal team is `≈`-equivalent to a generalized causal team with a
constant equation system (`conFree` of any member's equation system). -/
theorem GenCausalTeam.exists_equiv_const_of_isUniform {T : GenCausalTeam sig}
    (hunif : T.IsUniform) :
    ∃ (F : CausalEqns sig) (S : GenCausalTeam sig), T.Equiv S ∧ ∀ st ∈ S, st.eqns = F := by
  by_cases hne : T.Nonempty
  · obtain ⟨st₀, hst₀⟩ := hne
    let F₀ := st₀.eqns.conFree
    have hF₀r : F₀.IsRecursive := st₀.isRec.conFree
    have hcomp : ∀ st ∈ T, F₀.Compatible st.assign := fun st hst ↦
      CausalEqns.conFree_compatible_of_similar (hunif st₀ hst₀ st hst) st.compat
    let S : GenCausalTeam sig :=
      {st | ∃ st' : RecCausalState sig, ∃ hmem : st' ∈ T,
        st = ⟨st'.assign, F₀, hF₀r, hcomp st' hmem⟩}
    refine ⟨F₀, S, ?_, ?_⟩
    · rw [GenCausalTeam.equiv_iff_forall_exists]
      constructor
      · intro st hst
        refine ⟨⟨st.assign, F₀, hF₀r, hcomp st hst⟩, ⟨st, hst, rfl⟩, rfl, ?_⟩
        exact (CausalEqns.conFree_similar st₀.eqns).trans (hunif st₀ hst₀ st hst) |>.symm
      · rintro _ ⟨st', hmem, rfl⟩
        refine ⟨st', hmem, rfl, ?_⟩
        exact ((CausalEqns.conFree_similar st₀.eqns).trans (hunif st₀ hst₀ st' hmem)).symm
    · rintro _ ⟨_, _, rfl⟩
      rfl
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact ⟨⟨∅, fun _ ↦ ∅, fun _ h ↦ h, fun _ _ ↦ rfl, fun w _ ↦ Classical.arbitrary (sig.Ran w),
      fun _ _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩, ∅, GenCausalTeam.Equiv.refl ∅,
      fun _ h ↦ (Set.notMem_empty _ h).elim⟩

/-- Lemma `LEMCTMODELS` for `FormulaCOV`: `Γ ⊨^c ψ ↔ Γ, ⋎_{F} Φ^F ⊨^g ψ`. -/
theorem FormulaCOV.semEntailsCT_iff_unfCOV (Γ : Set (FormulaCOV sig)) (ψ : FormulaCOV sig) :
    SemEntailsCT Γ ψ ↔ SemEntailsGCT (insert (unfCOV sig) Γ) ψ := by
  constructor
  · intro h T hΓ
    have hunif : T.IsUniform :=
      (isUniform_iff_modelsGCT_unfCOV T).mpr (hΓ (unfCOV sig) (Set.mem_insert _ _))
    obtain ⟨F, S, hTS, hconst⟩ := GenCausalTeam.exists_equiv_const_of_isUniform hunif
    rw [modelsGCT_equiv hTS, modelsGCT_iff_modelsCT_toCausal hconst]
    refine h S.toCausal fun γ hγ ↦ ?_
    rw [← modelsGCT_iff_modelsCT_toCausal hconst, ← modelsGCT_equiv hTS]
    exact hΓ γ (Set.mem_insert_of_mem _ hγ)
  · intro h T hΓ
    rw [modelsCT_iff_modelsGCT_toGen]
    refine h T.toGen fun γ hγ ↦ ?_
    rcases Set.mem_insert_iff.mp hγ with rfl | hγΓ
    · rw [← isUniform_iff_modelsGCT_unfCOV]
      exact GenCausalTeam.isUniform_toGen T
    · rw [← modelsCT_iff_modelsGCT_toGen]
      exact hΓ γ hγΓ

/-- Lemma `LEMCTMODELS` for `FormulaCOD`: `Γ ⊨^c ψ ↔ Γ, ⋎_{F} Φ^F ⊨^g ψ`. -/
theorem FormulaCOD.semEntailsCT_iff_unfCOV (Γ : Set (FormulaCOD sig)) (ψ : FormulaCOD sig) :
    SemEntailsCT Γ ψ ↔
      FormulaCOV.SemEntailsGCT (insert (unfCOV sig) (FormulaCOD.toCOV '' Γ)) ψ.toCOV := by
  rw [← FormulaCOV.semEntailsCT_iff_unfCOV]
  constructor
  · intro h T hΓ
    rw [modelsCT_toCOV]
    exact h T fun γ hγ ↦ (modelsCT_toCOV T γ).mp (hΓ γ.toCOV ⟨γ, hγ, rfl⟩)
  · intro h T hΓ
    rw [← modelsCT_toCOV]
    refine h T ?_
    rintro _ ⟨γ, hγ, rfl⟩
    rw [modelsCT_toCOV]
    exact hΓ γ hγ

/-- Lemma `LEMCTMODELS` for `FormulaCO`: `Δ ⊨^c α ↔ Δ, ⋎_{F} Φ^F ⊨^g α`. -/
theorem FormulaCO.semEntailsCT_iff_unfCOV (Δ : Set (FormulaCO sig)) (α : FormulaCO sig) :
    SemEntailsCT Δ α ↔
      FormulaCOV.SemEntailsGCT (insert (unfCOV sig) (FormulaCO.toCOV '' Δ)) α.toCOV := by
  rw [← FormulaCOV.semEntailsCT_iff_unfCOV]
  constructor
  · intro h T hΔ
    rw [modelsCT_toCOV]
    exact h T fun δ hδ ↦ (modelsCT_toCOV T δ).mp (hΔ δ.toCOV ⟨δ, hδ, rfl⟩)
  · intro h T hΔ
    rw [← modelsCT_toCOV]
    refine h T ?_
    rintro _ ⟨δ, hδ, rfl⟩
    rw [modelsCT_toCOV]
    exact hΔ δ hδ

/-! ### Disjunction Property (`splitting_prop`) and Incompatible Collapse (`LEMORCOLLAPSE`) -/

/-- General splitting property for any `CO`-definable premise set and downward-closed predicates
over generalized causal teams (`splitting_prop`). -/
theorem splitting_prop_gen (Δ : Set (FormulaCO sig)) {m₁ m₂ : GenCausalTeam sig → Prop}
    (hm1 : ∀ {S T : GenCausalTeam sig}, S ⊆ T → m₁ T → m₁ S)
    (hm2 : ∀ {S T : GenCausalTeam sig}, S ⊆ T → m₂ T → m₂ S)
    (h : ∀ T : GenCausalTeam sig, (∀ δ ∈ Δ, δ.ModelsGCT T) → m₁ T ∨ m₂ T) :
    (∀ T : GenCausalTeam sig, (∀ δ ∈ Δ, δ.ModelsGCT T) → m₁ T) ∨
      (∀ T : GenCausalTeam sig, (∀ δ ∈ Δ, δ.ModelsGCT T) → m₂ T) := by
  by_contra hnot
  push Not at hnot
  obtain ⟨⟨T₁, hΔ1, hn1⟩, ⟨T₂, hΔ2, hn2⟩⟩ := hnot
  have hΔU : ∀ δ ∈ Δ, δ.ModelsGCT (T₁ ∪ T₂) := fun δ hδ ↦
    δ.modelsGCT_union (hΔ1 δ hδ) (hΔ2 δ hδ)
  rcases h (T₁ ∪ T₂) hΔU with hU1 | hU2
  · exact hn1 (hm1 Set.subset_union_left hU1)
  · exact hn2 (hm2 Set.subset_union_right hU2)

/-- Theorem `splitting_prop`: the disjunction property for `⋎` over generalized causal teams. -/
theorem FormulaCOV.splitting_prop (Δ : Set (FormulaCO sig)) (φ ψ : FormulaCOV sig)
    (h : SemEntailsGCT (FormulaCO.toCOV '' Δ) (.vvee φ ψ)) :
    SemEntailsGCT (FormulaCO.toCOV '' Δ) φ ∨ SemEntailsGCT (FormulaCO.toCOV '' Δ) ψ := by
  have h' : ∀ T : GenCausalTeam sig, (∀ δ ∈ Δ, δ.ModelsGCT T) → φ.ModelsGCT T ∨ ψ.ModelsGCT T := by
    intro T hΔ
    have hsat : ∀ γ ∈ FormulaCO.toCOV '' Δ, γ.ModelsGCT T := by
      rintro _ ⟨δ, hδ, rfl⟩
      rw [FormulaCO.modelsGCT_toCOV]
      exact hΔ δ hδ
    exact h T hsat
  rcases splitting_prop_gen Δ FormulaCOV.modelsGCT_mono FormulaCOV.modelsGCT_mono h' with h1 | h2
  · left
    intro T hsat
    exact h1 T fun δ hδ ↦ (FormulaCO.modelsGCT_toCOV T δ).mp (hsat δ.toCOV ⟨δ, hδ, rfl⟩)
  · right
    intro T hsat
    exact h2 T fun δ hδ ↦ (FormulaCO.modelsGCT_toCOV T δ).mp (hsat δ.toCOV ⟨δ, hδ, rfl⟩)

/-- Validity disjunction property for `⋎` over generalized causal teams. -/
theorem FormulaCOV.validGCT_vvee_iff (φ ψ : FormulaCOV sig) :
    (∀ T : GenCausalTeam sig, (FormulaCOV.vvee φ ψ).ModelsGCT T) ↔
      (∀ T : GenCausalTeam sig, φ.ModelsGCT T) ∨
        (∀ T : GenCausalTeam sig, ψ.ModelsGCT T) := by
  constructor
  · intro h
    have h' := splitting_prop (∅ : Set (FormulaCO sig)) φ ψ (fun T _ ↦ h T)
    rcases h' with h1 | h2
    · exact Or.inl fun T ↦ h1 T (by simp)
    · exact Or.inr fun T ↦ h2 T (by simp)
  · rintro (h | h) T
    · exact Or.inl (h T)
    · exact Or.inr (h T)

/-- Two `COv` formulas `φ, ψ` are causally incompatible if whenever nonempty causal teams
`S = (S^-, F)` and `T = (T^-, G)` satisfy `S ⊨^c φ` and `T ⊨^c ψ`, then `¬ F.Similar G`. -/
def FormulaCOV.CausallyIncompatible (φ ψ : FormulaCOV sig) : Prop :=
  ∀ {s t : Set (Assignment sig)} {hs : s.Nonempty} {ht : t.Nonempty}
    {F G : CausalEqns sig} {hFr : F.IsRecursive} {hGr : G.IsRecursive}
    {hFc : ∀ a ∈ s, F.Compatible a} {hGc : ∀ b ∈ t, G.Compatible b},
    φ.ModelsCT (CausalTeam.ofNonempty s hs F hFr hFc) →
      ψ.ModelsCT (CausalTeam.ofNonempty t ht G hGr hGc) → ¬ F.Similar G

/-- Causally incompatible formulas cannot both hold on nonempty subteams of the same causal team. -/
private theorem not_both_nonempty_of_causallyIncompatible {φ ψ : FormulaCOV sig}
    (hinc : φ.CausallyIncompatible ψ) {S T R : CausalTeam sig}
    (hSR : S.Subteam R) (hTR : T.Subteam R)
    (hφ : φ.ModelsCT S) (hψ : ψ.ModelsCT T) : S = .empty ∨ T = .empty := by
  cases S with
  | empty => exact Or.inl rfl
  | ofNonempty s hs F hFr hFc =>
    cases T with
    | empty => exact Or.inr rfl
    | ofNonempty t ht G hGr hGc =>
      cases R with
      | empty => exact (not_subteam_empty hSR).elim
      | ofNonempty r hr H hHr hHc =>
        have hFH : F = H := hSR.2
        have hGH : G = H := hTR.2
        exfalso
        exact hinc hφ hψ (hFH ▸ hGH ▸ CausalEqns.Similar.refl H)
where
  not_subteam_empty {s : Set (Assignment sig)} {hs : s.Nonempty} {F : CausalEqns sig}
      {hFr : F.IsRecursive} {hFc : ∀ a ∈ s, F.Compatible a}
      (h : (CausalTeam.ofNonempty s hs F hFr hFc).Subteam .empty) : False := h

/-- Lemma `LEMORCOLLAPSE` for a list of pairwise causally incompatible `COv` formulas over causal
teams: `bigOr l ≡^c bigVvee l`. -/
theorem FormulaCOV.modelsCT_bigOr_iff_bigVvee_of_pairwise (T : CausalTeam sig)
    (l : List (FormulaCOV sig)) (hpw : l.Pairwise CausallyIncompatible) :
    (FormulaCOV.bigOr sig l).ModelsCT T ↔ (FormulaCOV.bigVvee sig l).ModelsCT T := by
  constructor
  · intro h
    match l with
    | [] => exact h
    | [φ] => exact h
    | φ :: ψ :: rest =>
      simp only [bigOr_cons_cons, modelsCT_or] at h
      obtain ⟨T₁, T₂, h1, h2, hU, hm1, hm2⟩ := h
      have hpw_head : ∀ χ ∈ ψ :: rest, CausallyIncompatible φ χ :=
        (List.pairwise_cons.mp hpw).1
      have hpw_tail : (ψ :: rest).Pairwise CausallyIncompatible :=
        (List.pairwise_cons.mp hpw).2
      have hT1_or_T2 : T₁ = .empty ∨ T₂ = .empty := by
        cases T₁ with
        | empty => exact Or.inl rfl
        | ofNonempty s₁ hs₁ F hFr hFc =>
          right
          by_contra hne2
          have hT2_nonempty : T₂.teamComp.Nonempty := CausalTeam.nonempty_teamComp_iff.mpr hne2
          rw [modelsCT_iff_modelsGCT_toGen] at hm2
          have hrec2 := (modelsGCT_bigOr_iff T₂.toGen (ψ :: rest)).mp hm2
          obtain ⟨S, hSU, hSm⟩ := hrec2
          have hT2g_ne : T₂.toGen.Nonempty := by
            obtain ⟨s₀, hs₀⟩ := hT2_nonempty
            obtain ⟨G, hGr, hGc, hmem⟩ := CausalTeam.mem_toGen_of_mem_teamComp hs₀
            exact ⟨⟨s₀, G, hGr, hGc⟩, hmem⟩
          obtain ⟨st₀, hst₀⟩ := hT2g_ne
          have hstU : st₀ ∈ ⋃ i, S i := hSU.symm ▸ hst₀
          obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hstU
          let χ := (ψ :: rest)[i]
          have hχ_mem : χ ∈ ψ :: rest := List.getElem_mem i.isLt
          have hχ_sing : χ.ModelsGCT {st₀} :=
            χ.modelsGCT_mono (Set.singleton_subset_iff.mpr hi) (hSm i)
          have hχ_ct :
              χ.ModelsCT (CausalTeam.singleton st₀.assign st₀.eqns st₀.isRec st₀.compat) := by
            rw [modelsCT_iff_modelsGCT_toGen, CausalTeam.toGen_singleton]
            exact hχ_sing
          have hsing_sub :
              (CausalTeam.singleton st₀.assign st₀.eqns st₀.isRec st₀.compat).Subteam T := by
            rw [← GenCausalTeam.toGen_subteam_iff, CausalTeam.toGen_singleton,
              Set.singleton_subset_iff]
            exact GenCausalTeam.toGen_subteam_iff.mpr h2 hst₀
          rcases not_both_nonempty_of_causallyIncompatible (hpw_head χ hχ_mem) h1 hsing_sub
            hm1 hχ_ct with hE1 | hE2
          · cases hE1
          · cases hE2
      rcases hT1_or_T2 with rfl | rfl
      · have h2eq : T₂ = T := by
          cases T with
          | empty => exact CausalTeam.subteam_empty_iff.mp h2
          | ofNonempty t ht F hFr hFc =>
            cases T₂ with
            | empty =>
              simp only [CausalTeam.teamComp_empty, Set.empty_union,
                CausalTeam.teamComp_ofNonempty] at hU
              exact False.elim (ht.ne_empty hU.symm)
            | ofNonempty t₂ ht₂ G hGr hGc =>
              simp only [CausalTeam.teamComp_empty, Set.empty_union,
                CausalTeam.teamComp_ofNonempty] at hU
              have hG : G = F := h2.2
              subst hU; subst hG; rfl
        rw [bigVvee_cons_cons, modelsCT_vvee]
        right
        exact (modelsCT_bigOr_iff_bigVvee_of_pairwise T (ψ :: rest) hpw_tail).mp (h2eq ▸ hm2)
      · have h1eq : T₁ = T := by
          cases T with
          | empty => exact CausalTeam.subteam_empty_iff.mp h1
          | ofNonempty t ht F hFr hFc =>
            cases T₁ with
            | empty =>
              simp only [CausalTeam.teamComp_empty, Set.union_empty,
                CausalTeam.teamComp_ofNonempty] at hU
              exact False.elim (ht.ne_empty hU.symm)
            | ofNonempty t₁ ht₁ G hGr hGc =>
              simp only [CausalTeam.teamComp_empty, Set.union_empty,
                CausalTeam.teamComp_ofNonempty] at hU
              have hG : G = F := h1.2
              subst hU; subst hG; rfl
        rw [bigVvee_cons_cons, modelsCT_vvee]
        left
        exact h1eq ▸ hm1
  · intro h
    match l with
    | [] => exact h
    | [φ] => exact h
    | φ :: ψ :: rest =>
      rw [bigVvee_cons_cons, modelsCT_vvee] at h
      rw [bigOr_cons_cons, modelsCT_or]
      rcases h with h1 | h2
      · refine ⟨T, .empty, CausalTeam.Subteam.refl T, CausalTeam.empty_subteam T,
          by simp, h1, ?_⟩
        exact (FormulaCOV.bigOr sig (ψ :: rest)).modelsCT_empty
      · refine ⟨.empty, T, CausalTeam.empty_subteam T, CausalTeam.Subteam.refl T,
          by simp, φ.modelsCT_empty, ?_⟩
        exact (modelsCT_bigOr_iff_bigVvee_of_pairwise T (ψ :: rest)
          (List.pairwise_cons.mp hpw).2).mpr h2
termination_by l.length

/-- For non-similar `F` and `G`, `Φ^F` and `Φ^G` are causally incompatible. -/
theorem phiEqns_causallyIncompatible {F G : CausalEqns sig} (hnsim : ¬ F.Similar G) :
    FormulaCOV.CausallyIncompatible (phiEqns F).toCOV (phiEqns G).toCOV := by
  intro s t hs ht F' G' hFr hGr hFc hGc hF hG hF'G'
  rw [FormulaCO.modelsCT_toCOV, modelsCT_phiEqns] at hF hG
  exact hnsim (hF.symm.trans (hF'G'.trans hG))

/-- Over generalized causal teams, `Φ^F ∨ Φ^G` does not collapse to `Φ^F ⋎ Φ^G` when `F ≁ G`
and both are recursive. -/
theorem not_semEquivGCT_phiEqns_or_vvee {F G : CausalEqns sig} (hFr : F.IsRecursive)
    (hGr : G.IsRecursive) (hnsim : ¬ F.Similar G) :
    ¬ ((phiEqns F).toCOV.or (phiEqns G).toCOV).SemEquivGCT
        ((phiEqns F).toCOV.vvee (phiEqns G).toCOV) := by
  intro heqv
  obtain ⟨s₁, hc1⟩ := hFr.exists_compatible
  obtain ⟨s₂, hc2⟩ := hGr.exists_compatible
  let st₁ : RecCausalState sig := ⟨s₁, F, hFr, hc1⟩
  let st₂ : RecCausalState sig := ⟨s₂, G, hGr, hc2⟩
  let T : GenCausalTeam sig := {st₁, st₂}
  have hor : ((phiEqns F).toCOV.or (phiEqns G).toCOV).ModelsGCT T := by
    refine ⟨{st₁}, {st₂}, rfl, ?_, ?_⟩
    · rw [FormulaCO.modelsGCT_toCOV, modelsGCT_phiEqns]
      intro st hst
      simp only [Set.mem_singleton_iff] at hst
      subst hst
      exact CausalEqns.Similar.refl F
    · rw [FormulaCO.modelsGCT_toCOV, modelsGCT_phiEqns]
      intro st hst
      simp only [Set.mem_singleton_iff] at hst
      subst hst
      exact CausalEqns.Similar.refl G
  have hvvee := (heqv T).mp hor
  rcases hvvee with hF | hG
  · rw [FormulaCO.modelsGCT_toCOV, modelsGCT_phiEqns] at hF
    exact hnsim (hF st₂ (Set.mem_insert_of_mem _ rfl)).symm
  · rw [FormulaCO.modelsGCT_toCOV, modelsGCT_phiEqns] at hG
    exact hnsim (hG st₁ (Set.mem_insert _ _))

end CharEqns

end Papers.arxiv_2201_08750
