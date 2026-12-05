module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fausto Barbero and Fan Yang, "Characterizing counterfactuals and dependencies over causal and
generalized causal teams", arXiv:2201.08750v1 (2022-01-21), https://arxiv.org/abs/2201.08750.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
theorems, and proofs translated and formalized in Lean 4; no endorsement by the original authors or
copyright holders is implied. See README.md. -/

public import Papers.arxiv_2201_08750.ExpressivityCO

/-!
# Expressive Power of `COv` and `COd` (`TEOCHARCODGCT` / `TEOCHARCDU`)

Formalizes Section 5.1 of `BarberoYang.tex`
(`arXiv:2201.08750v1`): quotient size `|T / ≈|` (`cardQuot`), formulas `μ` and `χ` (`phi_u_lm`)
and simplification of `χ` over causal teams, size formulas `χ_k` (`LEM_chi_prop`), complement
formulas `Ξ^T` (`LEMNOTSUB`), and expressive completeness of `COv` and `COd` for nonempty
downward-closed and `≈`-closed team classes (`char_cov_cod`).

## Main declarations

- `RecCausalState.setoid`, `GenCausalTeam.quotFinset`, `GenCausalTeam.cardQuot`,
  `CausalTeam.cardQuot_toGen`
- `muFormula`, `chiFormula`, `modelsGCT_muFormula_of_forall_assign_eq`, `modelsGCT_chiFormula`,
  `semEquivCT_chiFormula_conVars`
- `chiCardFormula`, `modelsGCT_chiCardFormula`, `modelsCT_chiCardFormula`
- `xiExtFormula`, `xiExtFormulaCT`, `modelsGCT_xiExtFormula`, `modelsCT_xiExtFormula`
- `GCTClass.DefinableByCOV`, `GCTClass.DefinableByCOD`, `GCTClass.char_cov_cod`,
  `CTClass.DefinableByCOV`, `CTClass.DefinableByCOD`, `CTClass.char_cov_cod`

## Source correspondence

- `BarberoYang.tex` (`arXiv:2201.08750v1`), Section 5.1:
  quotient size `|T / ≈|`, Lemma , causal-team simplification of `χ`,
  Proposition , Lemma , and Theorems
   / .

## Formalization Notes

None in Section 5.1.
-/

@[expose] public section

namespace Papers.arxiv_2201_08750

universe u v

section ExpressivityExt
variable {sig : CausalSignature.{u, v}}

/-! ### Quotient Size `|T / ≈|` -/

/-- Setoid on recursive causal states induced by causal equivalence `≈`. -/
def RecCausalState.setoid (sig : CausalSignature.{u, v}) : Setoid (RecCausalState sig) where
  r := RecCausalState.Equiv
  iseqv := ⟨RecCausalState.Equiv.refl, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩

@[simp] theorem RecCausalState.setoid_r (a b : RecCausalState sig) :
    (RecCausalState.setoid sig).r a b ↔ a.Equiv b := .rfl

theorem RecCausalState.quotient_mk_eq_iff (a b : RecCausalState sig) :
    Quotient.mk (RecCausalState.setoid sig) a = Quotient.mk (RecCausalState.setoid sig) b ↔
      a.Equiv b :=
  Quotient.eq (r := RecCausalState.setoid sig)

/-- Finite set of `≈`-equivalence classes of states in a generalized causal team `T`. -/
noncomputable def GenCausalTeam.quotFinset (T : GenCausalTeam sig) :
    Finset (Quotient (RecCausalState.setoid sig)) := by
  classical exact (Finset.univ.filter (· ∈ T)).image (Quotient.mk (RecCausalState.setoid sig))

@[simp] theorem GenCausalTeam.mem_quotFinset_iff {T : GenCausalTeam sig}
    {q : Quotient (RecCausalState.setoid sig)} :
    q ∈ T.quotFinset ↔ ∃ st ∈ T, Quotient.mk (RecCausalState.setoid sig) st = q := by
  classical simp [quotFinset]

theorem GenCausalTeam.quotFinset_mono {S T : GenCausalTeam sig} (h : S ⊆ T) :
    S.quotFinset ⊆ T.quotFinset := fun _ hq ↦ by
  obtain ⟨st, hst, rfl⟩ := mem_quotFinset_iff.mp hq
  exact mem_quotFinset_iff.mpr ⟨st, h hst, rfl⟩

theorem GenCausalTeam.quotFinset_equiv {S T : GenCausalTeam sig} (h : S.Equiv T) :
    S.quotFinset = T.quotFinset := by
  have he := (equiv_iff_forall_exists S T).mp h
  ext q; simp only [mem_quotFinset_iff]; constructor
  · rintro ⟨a, ha, rfl⟩; obtain ⟨b, hb, hab⟩ := he.1 a ha
    exact ⟨b, hb, ((RecCausalState.quotient_mk_eq_iff a b).mpr hab).symm⟩
  · rintro ⟨b, hb, rfl⟩; obtain ⟨a, ha, hab⟩ := he.2 b hb
    exact ⟨a, ha, (RecCausalState.quotient_mk_eq_iff a b).mpr hab⟩

/-- Size `|T / ≈|` of a generalized causal team `T`, the cardinality of `T / ≈`. -/
noncomputable def GenCausalTeam.cardQuot (T : GenCausalTeam sig) : ℕ := T.quotFinset.card

lemma GenCausalTeam.cardQuot_def (T : GenCausalTeam sig) : T.cardQuot = T.quotFinset.card := rfl

@[simp] theorem GenCausalTeam.cardQuot_empty : (∅ : GenCausalTeam sig).cardQuot = 0 := by
  rw [cardQuot_def, Finset.card_eq_zero]; ext q; simp

@[simp] theorem GenCausalTeam.cardQuot_singleton (st : RecCausalState sig) :
    ({st} : GenCausalTeam sig).cardQuot = 1 := by
  have h : ({st} : GenCausalTeam sig).quotFinset = {Quotient.mk (RecCausalState.setoid sig) st} :=
    by ext q; simp [eq_comm]
  rw [cardQuot_def, h, Finset.card_singleton]

@[simp] theorem GenCausalTeam.cardQuot_eq_zero_iff {T : GenCausalTeam sig} :
    T.cardQuot = 0 ↔ T = ∅ := by
  rw [cardQuot_def, Finset.card_eq_zero]; constructor
  · intro h; ext st; simp only [Set.mem_empty_iff_false, iff_false]; intro hst
    have hm : Quotient.mk (RecCausalState.setoid sig) st ∈ T.quotFinset :=
      mem_quotFinset_iff.mpr ⟨st, hst, rfl⟩
    rw [h] at hm; simp at hm
  · rintro rfl; ext q; simp

theorem GenCausalTeam.cardQuot_pos_iff {T : GenCausalTeam sig} : 0 < T.cardQuot ↔ T.Nonempty := by
  rw [Nat.pos_iff_ne_zero, ne_eq, cardQuot_eq_zero_iff, Set.nonempty_iff_ne_empty]

theorem GenCausalTeam.cardQuot_le_one_iff {T : GenCausalTeam sig} :
    T.cardQuot ≤ 1 ↔ ∀ a ∈ T, ∀ b ∈ T, a.Equiv b := by
  rw [cardQuot_def, Finset.card_le_one]; constructor
  · intro h a ha b hb
    exact (RecCausalState.quotient_mk_eq_iff a b).mp
      (h _ (mem_quotFinset_iff.mpr ⟨a, ha, rfl⟩) _ (mem_quotFinset_iff.mpr ⟨b, hb, rfl⟩))
  · intro h q₁ hq₁ q₂ hq₂
    obtain ⟨a, ha, rfl⟩ := mem_quotFinset_iff.mp hq₁
    obtain ⟨b, hb, rfl⟩ := mem_quotFinset_iff.mp hq₂
    exact (RecCausalState.quotient_mk_eq_iff a b).mpr (h a ha b hb)

theorem GenCausalTeam.cardQuot_mono {S T : GenCausalTeam sig} (h : S ⊆ T) :
    S.cardQuot ≤ T.cardQuot := Finset.card_le_card (quotFinset_mono h)

theorem GenCausalTeam.cardQuot_union_le (S T : GenCausalTeam sig) :
    (S ∪ T).cardQuot ≤ S.cardQuot + T.cardQuot := by
  classical
  have hsub : (S ∪ T).quotFinset ⊆ S.quotFinset ∪ T.quotFinset := fun q hq ↦ by
    obtain ⟨st, hst | hst, rfl⟩ := mem_quotFinset_iff.mp hq
    exacts [Finset.mem_union_left _ (mem_quotFinset_iff.mpr ⟨st, hst, rfl⟩),
      Finset.mem_union_right _ (mem_quotFinset_iff.mpr ⟨st, hst, rfl⟩)]
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le S.quotFinset T.quotFinset)

theorem GenCausalTeam.cardQuot_equiv {S T : GenCausalTeam sig} (h : S.Equiv T) :
    S.cardQuot = T.cardQuot := by rw [cardQuot_def, cardQuot_def, quotFinset_equiv h]

/-- For a uniform generalized causal team `T`, `|T / ≈| = |T^-|`. -/
theorem GenCausalTeam.cardQuot_of_isUniform {T : GenCausalTeam sig} (hunif : T.IsUniform) :
    T.cardQuot = (Set.toFinite T.teamComp).toFinset.card := by
  classical
  let f : Quotient (RecCausalState.setoid sig) → Assignment sig :=
    Quotient.lift RecCausalState.assign fun _ _ h ↦ h.1
  have himg : T.quotFinset.image f = (Set.toFinite T.teamComp).toFinset := by
    ext a
    simp only [Finset.mem_image, mem_quotFinset_iff, Set.Finite.mem_toFinset, mem_teamComp_iff]
    exact ⟨by rintro ⟨_, ⟨st, hst, rfl⟩, rfl⟩; exact ⟨st, hst, rfl⟩,
      by rintro ⟨st, hst, rfl⟩
         exact ⟨Quotient.mk (RecCausalState.setoid sig) st, ⟨st, hst, rfl⟩, rfl⟩⟩
  have hinj : Set.InjOn f T.quotFinset := by
    intro q₁ hq₁ q₂ hq₂ hfeq
    obtain ⟨st₁, h1, rfl⟩ := mem_quotFinset_iff.mp hq₁
    obtain ⟨st₂, h2, rfl⟩ := mem_quotFinset_iff.mp hq₂
    exact (RecCausalState.quotient_mk_eq_iff st₁ st₂).mpr ⟨hfeq, hunif st₁ h1 st₂ h2⟩
  rw [cardQuot_def, ← himg, Finset.card_image_of_injOn hinj]

/-- For any causal team `T`, `|T^g / ≈| = |T^-|`. -/
@[simp] theorem CausalTeam.cardQuot_toGen (T : CausalTeam sig) :
    T.toGen.cardQuot = (Set.toFinite T.teamComp).toFinset.card := by
  rw [GenCausalTeam.cardQuot_of_isUniform (GenCausalTeam.isUniform_toGen T),
    GenCausalTeam.teamComp_toGen]

theorem GenCausalTeam.singleton_preceq_iff {st : RecCausalState sig} {T : GenCausalTeam sig} :
    ({st} : GenCausalTeam sig).Preceq T ↔
      ∃ rt ∈ T, rt.assign = st.assign ∧ rt.eqns.Similar st.eqns := by
  rw [preceq_def]; constructor
  · rintro ⟨R, hR, hRT⟩
    obtain ⟨rt, hrt, heq⟩ := ((equiv_iff_forall_exists {st} R).mp hR).1 st rfl
    exact ⟨rt, hRT hrt, heq.1.symm, heq.2.symm⟩
  · rintro ⟨rt, hrt, ha, hs⟩
    exact ⟨{rt}, (equiv_singleton_iff st rt).mpr ⟨ha.symm, hs.symm⟩,
      Set.singleton_subset_iff.mpr hrt⟩

private lemma GenCausalTeam.quotFinset_subset_of_forall_singleton_preceq {S T : GenCausalTeam sig}
    (h : ∀ st ∈ S, ({st} : GenCausalTeam sig).Preceq T) : S.quotFinset ⊆ T.quotFinset := by
  intro q hq
  obtain ⟨st, hst, rfl⟩ := mem_quotFinset_iff.mp hq
  obtain ⟨rt, hrt, ha, hs⟩ := singleton_preceq_iff.mp (h st hst)
  exact mem_quotFinset_iff.mpr ⟨rt, hrt,
    ((RecCausalState.quotient_mk_eq_iff st rt).mpr ⟨ha.symm, hs.symm⟩).symm⟩

theorem GenCausalTeam.cardQuot_le_of_forall_singleton_preceq {S T : GenCausalTeam sig}
    (h : ∀ st ∈ S, ({st} : GenCausalTeam sig).Preceq T) : S.cardQuot ≤ T.cardQuot :=
  Finset.card_le_card (quotFinset_subset_of_forall_singleton_preceq h)

theorem GenCausalTeam.cardQuot_lt_of_forall_singleton_preceq {S T : GenCausalTeam sig}
    (h : ∀ st ∈ S, ({st} : GenCausalTeam sig).Preceq T)
    (hnot : ∃ rt ∈ T, ¬ ({rt} : GenCausalTeam sig).Preceq S) : S.cardQuot < T.cardQuot := by
  refine Finset.card_lt_card ⟨quotFinset_subset_of_forall_singleton_preceq h, fun hsub ↦ ?_⟩
  obtain ⟨rt, hrt, hn⟩ := hnot
  obtain ⟨st, hst, heq⟩ := mem_quotFinset_iff.mp
    (hsub (mem_quotFinset_iff.mpr ⟨rt, hrt, rfl⟩))
  have heqv := (RecCausalState.quotient_mk_eq_iff st rt).mp heq
  exact hn (singleton_preceq_iff.mpr ⟨st, hst, heqv.1, heqv.2⟩)

/-! ### Formulas `μ` and `χ` (`phi_u_lm`) -/

/-- The `COd`-formula `μ := ⋀_{V ∈ Dom} ⋀_{w ∈ Ran(Dom \ {V})} (Dom \ {V} = w □→ =(V))`
characterizing uniformity when `|T^-| ≤ 1`. -/
noncomputable def muFormula (sig : CausalSignature.{u, v}) : FormulaCOD sig :=
  FormulaCOD.bigAnd sig ((Finset.univ : Finset sig.Dom).toList.map fun V ↦
    FormulaCOD.bigAnd sig ((allAssignmentsList sig).map fun s ↦
      .cf (antOfFinset (domEraseFinset sig V) s) (.conAtom V)))

lemma muFormula_def (sig : CausalSignature.{u, v}) :
    muFormula sig = FormulaCOD.bigAnd sig ((Finset.univ : Finset sig.Dom).toList.map fun V ↦
      FormulaCOD.bigAnd sig ((allAssignmentsList sig).map fun s ↦
        .cf (antOfFinset (domEraseFinset sig V) s) (.conAtom V))) := rfl

/-- The `COd`-formula `χ := μ ∧ ⋀_{V ∈ Dom} =(V)` characterizing `|T / ≈| ≤ 1` (`phi_u_lm`). -/
noncomputable def chiFormula (sig : CausalSignature.{u, v}) : FormulaCOD sig :=
  .and (muFormula sig)
    (FormulaCOD.bigAnd sig ((Finset.univ : Finset sig.Dom).toList.map FormulaCOD.conAtom))

lemma chiFormula_def (sig : CausalSignature.{u, v}) :
    chiFormula sig = .and (muFormula sig)
      (FormulaCOD.bigAnd sig ((Finset.univ : Finset sig.Dom).toList.map FormulaCOD.conAtom)) :=
  rfl

private lemma interveneState_domErase_assign_of_mem {st : RecCausalState sig} {V : sig.Dom}
    {s : Assignment sig} (hV : V ∈ st.eqns.endo) :
    (interveneState (antOfFinset (domEraseFinset sig V) s) st).assign V = st.eqns.fn V s := by
  simp only [interveneState_assign]
  rw [interveneAssign_eq st.eqns st.isRec, antToMap_antOfFinset_of_notMem (by simp)]
  classical
  simp only [hV, ↓reduceIte]
  refine st.eqns.fn_dep V _ s fun p hp ↦ ?_
  have hmem : p ∈ domEraseFinset sig V :=
    mem_domEraseFinset.mpr fun h ↦ st.eqns.self_not_mem_pa V (h ▸ hp)
  rw [interveneAssign_eq st.eqns st.isRec, antToMap_antOfFinset_of_mem hmem]

private lemma interveneState_domErase_assign_of_notMem {st : RecCausalState sig} {V : sig.Dom}
    {s : Assignment sig} (hV : V ∉ st.eqns.endo) :
    (interveneState (antOfFinset (domEraseFinset sig V) s) st).assign V = st.assign V := by
  simp only [interveneState_assign]
  rw [interveneAssign_eq st.eqns st.isRec, antToMap_antOfFinset_of_notMem (by simp)]
  classical simp [hV]

private theorem modelsGCT_muFormula_iff (T : GenCausalTeam sig) :
    (muFormula sig).ModelsGCT T ↔
      ∀ (V : sig.Dom) (s : Assignment sig), ∀ st₁ ∈ T, ∀ st₂ ∈ T,
        (interveneState (antOfFinset (domEraseFinset sig V) s) st₁).assign V =
          (interveneState (antOfFinset (domEraseFinset sig V) s) st₂).assign V := by
  rw [muFormula_def]
  simp only [FormulaCOD.modelsGCT_bigAnd, List.mem_map, Finset.mem_toList, Finset.mem_univ,
    mem_allAssignmentsList, true_and, forall_exists_index, forall_apply_eq_imp_iff,
    FormulaCOD.modelsGCT_cf, FormulaCOD.modelsGCT_conAtom]
  exact ⟨fun h V s st₁ h1 st₂ h2 ↦
      h V s (isConsistentAnt_antOfFinset _ _) _ ⟨st₁, h1, rfl⟩ _ ⟨st₂, h2, rfl⟩,
    by rintro h V s _ _ ⟨st₁, h1, rfl⟩ _ ⟨st₂, h2, rfl⟩; exact h V s st₁ h1 st₂ h2⟩

/-- Lemma `phi_u_lm` (i) in generalized `|T^-| ≤ 1` form: if all states in `T` share the same
assignment, then `T ⊨^g μ ↔ T` is uniform. -/
theorem modelsGCT_muFormula_of_forall_assign_eq {T : GenCausalTeam sig}
    (heq : ∀ a ∈ T, ∀ b ∈ T, a.assign = b.assign) :
    (muFormula sig).ModelsGCT T ↔ T.IsUniform := by
  classical
  rw [modelsGCT_muFormula_iff, GenCausalTeam.isUniform_def]
  constructor
  · intro h a ha b hb
    have hab : a.assign = b.assign := heq a ha b hb
    have hval (V : sig.Dom) (s : Assignment sig) :
        (if V ∈ a.eqns.endo then a.eqns.fn V s else a.assign V) =
          (if V ∈ b.eqns.endo then b.eqns.fn V s else b.assign V) := by
      have hm := h V s a ha b hb
      by_cases haV : V ∈ a.eqns.endo <;> by_cases hbV : V ∈ b.eqns.endo
      · simp only [haV, hbV, ↓reduceIte]
        rwa [← interveneState_domErase_assign_of_mem haV,
          ← interveneState_domErase_assign_of_mem hbV]
      · simp only [haV, hbV, ↓reduceIte]
        rwa [← interveneState_domErase_assign_of_mem haV,
          ← interveneState_domErase_assign_of_notMem hbV]
      · simp only [haV, hbV, ↓reduceIte]
        rwa [← interveneState_domErase_assign_of_notMem haV,
          ← interveneState_domErase_assign_of_mem hbV]
      · simp only [haV, hbV, ↓reduceIte, hab]
    have hsub {F G : CausalEqns sig} {s₀ : Assignment sig}
        (hFG : ∀ V s, (if V ∈ F.endo then F.fn V s else s₀ V) =
          (if V ∈ G.endo then G.fn V s else s₀ V)) :
        F.endo \ F.conVars ⊆ G.endo \ G.conVars := by
      intro V ⟨hVF, hVnc⟩
      have hnc : ¬ ∃ c : sig.Ran V, ∀ s, F.fn V s = c := fun ⟨c, hc⟩ ↦ hVnc ⟨hVF, c, hc⟩
      push Not at hnc
      let s₁ : Assignment sig := fun _ ↦ Classical.arbitrary _
      obtain ⟨s₂, hs₂⟩ := hnc (F.fn V s₁)
      have hne12 : F.fn V s₁ ≠ F.fn V s₂ := fun e ↦ hs₂ e.symm
      have hv1 := hFG V s₁; have hv2 := hFG V s₂
      simp only [hVF, ↓reduceIte] at hv1 hv2
      have hVG : V ∈ G.endo := by
        by_contra hnot; simp only [hnot, ↓reduceIte] at hv1 hv2; exact hne12 (hv1.trans hv2.symm)
      refine ⟨hVG, fun ⟨_, c, hGc⟩ ↦ ?_⟩
      simp only [hVG, ↓reduceIte, hGc] at hv1 hv2
      exact hne12 (hv1.trans hv2.symm)
    have hEq : a.eqns.endo \ a.eqns.conVars = b.eqns.endo \ b.eqns.conVars :=
      Set.Subset.antisymm (hsub fun V s ↦ hab ▸ hval V s) (hsub fun V s ↦ (hab ▸ hval V s).symm)
    refine ⟨hEq, fun V hV s ↦ ?_⟩
    have hVb : V ∈ b.eqns.endo \ b.eqns.conVars := hEq ▸ hV
    simpa [hV.1, hVb.1] using hval V s
  · intro hunif V s st₁ h1 st₂ h2
    have heqv : (interveneState (antOfFinset (domEraseFinset sig V) s) st₁).Equiv
        (interveneState (antOfFinset (domEraseFinset sig V) s) st₂) :=
      RecCausalState.Equiv.interveneState _ ⟨heq st₁ h1 st₂ h2, hunif st₁ h1 st₂ h2⟩
    exact congrFun heqv.1 V

/-- Lemma `phi_u_lm` (i) for `|T^-| = 1`: if `T^- = {s}`, then `T ⊨^g μ ↔ T` is uniform. -/
theorem modelsGCT_muFormula_of_teamComp_eq_singleton {T : GenCausalTeam sig} {s : Assignment sig}
    (hcomp : T.teamComp = {s}) : (muFormula sig).ModelsGCT T ↔ T.IsUniform :=
  modelsGCT_muFormula_of_forall_assign_eq fun a ha b hb ↦ by
    have ha' : a.assign = s := by
      simpa [hcomp] using GenCausalTeam.mem_teamComp_iff.mpr ⟨a, ha, rfl⟩
    have hb' : b.assign = s := by
      simpa [hcomp] using GenCausalTeam.mem_teamComp_iff.mpr ⟨b, hb, rfl⟩
    exact ha'.trans hb'.symm

/-- Lemma `phi_u_lm` (ii): `T ⊨^g χ ↔ |T / ≈| ≤ 1`. -/
theorem modelsGCT_chiFormula (T : GenCausalTeam sig) :
    (chiFormula sig).ModelsGCT T ↔ T.cardQuot ≤ 1 := by
  rw [chiFormula_def, FormulaCOD.modelsGCT_and, FormulaCOD.modelsGCT_bigAnd]
  have hcon : (∀ φ ∈ (Finset.univ : Finset sig.Dom).toList.map FormulaCOD.conAtom,
      φ.ModelsGCT T) ↔ ∀ st₁ ∈ T, ∀ st₂ ∈ T, st₁.assign = st₂.assign := by
    simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and,
      forall_exists_index, forall_apply_eq_imp_iff, FormulaCOD.modelsGCT_conAtom]
    exact ⟨fun h st₁ h1 st₂ h2 ↦ funext fun V ↦ h V st₁ h1 st₂ h2,
      fun h V st₁ h1 st₂ h2 ↦ congrFun (h st₁ h1 st₂ h2) V⟩
  rw [hcon, GenCausalTeam.cardQuot_le_one_iff]
  constructor
  · rintro ⟨hmu, hass⟩ a ha b hb
    exact ⟨hass a ha b hb, (modelsGCT_muFormula_of_forall_assign_eq hass).mp hmu a ha b hb⟩
  · intro heqv
    have hass : ∀ st₁ ∈ T, ∀ st₂ ∈ T, st₁.assign = st₂.assign :=
      fun st₁ h1 st₂ h2 ↦ (heqv st₁ h1 st₂ h2).1
    exact ⟨(modelsGCT_muFormula_of_forall_assign_eq hass).mpr
      (fun st₁ h1 st₂ h2 ↦ (heqv st₁ h1 st₂ h2).2), hass⟩

/-- Corollary of `phi_u_lm` (L3280): over causal teams, `χ ≡^c ⋀_{V ∈ Dom} =(V)`. -/
theorem semEquivCT_chiFormula_conVars (sig : CausalSignature.{u, v}) :
    (chiFormula sig).SemEquivCT
      (FormulaCOD.bigAnd sig ((Finset.univ : Finset sig.Dom).toList.map FormulaCOD.conAtom)) := by
  intro S
  rw [FormulaCOD.modelsCT_iff_modelsGCT_toGen, modelsGCT_chiFormula, CausalTeam.cardQuot_toGen,
    FormulaCOD.modelsCT_iff_modelsGCT_toGen, FormulaCOD.modelsGCT_bigAnd]
  simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and,
    forall_exists_index, forall_apply_eq_imp_iff, FormulaCOD.modelsGCT_conAtom]
  rw [Finset.card_le_one]
  constructor
  · intro h V st₁ h1 st₂ h2
    exact congrFun (h st₁.assign
      ((Set.Finite.mem_toFinset _).mpr (CausalTeam.assign_mem_teamComp_of_mem_toGen h1))
      st₂.assign
      ((Set.Finite.mem_toFinset _).mpr (CausalTeam.assign_mem_teamComp_of_mem_toGen h2))) V
  · intro h s₁ hs₁ s₂ hs₂
    obtain ⟨F₁, hr₁, hc₁, h1⟩ :=
      CausalTeam.mem_toGen_of_mem_teamComp ((Set.Finite.mem_toFinset _).mp hs₁)
    obtain ⟨F₂, hr₂, hc₂, h2⟩ :=
      CausalTeam.mem_toGen_of_mem_teamComp ((Set.Finite.mem_toFinset _).mp hs₂)
    exact funext fun V ↦ h V ⟨s₁, F₁, hr₁, hc₁⟩ h1 ⟨s₂, F₂, hr₂, hc₂⟩ h2

/-! ### Cardinality Formulas `χ_k` (`LEM_chi_prop`) -/

/-- The `COd`-formula `χ_k` defining `|T / ≈| ≤ k`, with `χ_0 = ⊥` and `χ_{k+1} = ⋁_{i=1}^{k+1} χ`.
-/
noncomputable def chiCardFormula (sig : CausalSignature.{u, v}) (k : ℕ) : FormulaCOD sig :=
  FormulaCOD.bigOr sig (List.replicate k (chiFormula sig))

lemma chiCardFormula_def (sig : CausalSignature.{u, v}) (k : ℕ) :
    chiCardFormula sig k = FormulaCOD.bigOr sig (List.replicate k (chiFormula sig)) := rfl

@[simp] theorem chiCardFormula_zero (sig : CausalSignature.{u, v}) :
    chiCardFormula sig 0 = (FormulaCO.bot sig).toCOD := rfl

@[simp] theorem chiCardFormula_one (sig : CausalSignature.{u, v}) :
    chiCardFormula sig 1 = chiFormula sig := rfl

@[simp] theorem chiCardFormula_succ_succ (sig : CausalSignature.{u, v}) (k : ℕ) :
    chiCardFormula sig (k + 2) = .or (chiFormula sig) (chiCardFormula sig (k + 1)) := rfl

/-- Proposition `LEM_chi_prop` (i): for any `k : ℕ` and generalized causal team `T`,
`T ⊨^g χ_k ↔ |T / ≈| ≤ k`. -/
theorem modelsGCT_chiCardFormula (T : GenCausalTeam sig) (k : ℕ) :
    (chiCardFormula sig k).ModelsGCT T ↔ T.cardQuot ≤ k := by
  induction k generalizing T with
  | zero =>
    rw [chiCardFormula_zero, FormulaCO.modelsGCT_toCOD, FormulaCO.modelsGCT_bot,
      Nat.le_zero, GenCausalTeam.cardQuot_eq_zero_iff]
  | succ k ih =>
    cases k with
    | zero => exact modelsGCT_chiFormula T
    | succ k =>
      rw [chiCardFormula_succ_succ, FormulaCOD.modelsGCT_or]
      constructor
      · rintro ⟨T₁, T₂, hU, h1, h2⟩
        have hc1 : T₁.cardQuot ≤ 1 := (modelsGCT_chiFormula T₁).mp h1
        have hc2 : T₂.cardQuot ≤ k + 1 := (ih T₂).mp h2
        have hle := hU ▸ GenCausalTeam.cardQuot_union_le T₁ T₂
        omega
      · intro hcard
        by_cases hne : T.Nonempty
        · obtain ⟨st₀, hst₀⟩ := hne
          let T₁ : GenCausalTeam sig := {st ∈ T | st.Equiv st₀}
          let T₂ : GenCausalTeam sig := {st ∈ T | ¬ st.Equiv st₀}
          refine ⟨T₁, T₂, ?_, ?_, ?_⟩
          · ext st; simp only [Set.mem_union, Set.mem_sep_iff, T₁, T₂]; tauto
          · rw [modelsGCT_chiFormula, GenCausalTeam.cardQuot_le_one_iff]
            exact fun a ha b hb ↦ ha.2.trans hb.2.symm
          · rw [ih]
            have hlt : T₂.cardQuot < T.cardQuot := by
              refine Finset.card_lt_card ⟨GenCausalTeam.quotFinset_mono (fun _ h ↦ h.1), ?_⟩
              intro hsub
              obtain ⟨st, hst, heq⟩ := GenCausalTeam.mem_quotFinset_iff.mp
                (hsub (GenCausalTeam.mem_quotFinset_iff.mpr ⟨st₀, hst₀, rfl⟩))
              exact hst.2 ((RecCausalState.quotient_mk_eq_iff st st₀).mp heq)
            omega
        · rw [Set.not_nonempty_iff_eq_empty.mp hne]
          exact ⟨∅, ∅, Set.union_empty ∅,
            FormulaCOD.modelsGCT_empty _, FormulaCOD.modelsGCT_empty _⟩

/-- Proposition `LEM_chi_prop` (ii): for any `k : ℕ` and causal team `T`,
`T ⊨^c χ_k ↔ |T^-| ≤ k`. -/
theorem modelsCT_chiCardFormula (T : CausalTeam sig) (k : ℕ) :
    (chiCardFormula sig k).ModelsCT T ↔ (Set.toFinite T.teamComp).toFinset.card ≤ k := by
  rw [FormulaCOD.modelsCT_iff_modelsGCT_toGen, modelsGCT_chiCardFormula, CausalTeam.cardQuot_toGen]

/-! ### Complement Formula `Ξ^T` (`LEMNOTSUB`) -/

/-- Pairs `(s, F)` with `s ∈ T^-` and `{(s, F)} ⋠ T` used in the third disjunct of `Ξ^T`. -/
noncomputable def xiExtPairs (T : GenCausalTeam sig) :
    List (Assignment sig × CausalEqns sig) := by
  classical
  exact ((allAssignmentsList sig).flatMap fun s ↦ (causalEqnsList sig).map (s, ·)).filter
    fun p ↦ p.1 ∈ T.teamComp ∧ ¬ ∃ rt ∈ T, rt.assign = p.1 ∧ rt.eqns.Similar p.2

@[simp] theorem mem_xiExtPairs {T : GenCausalTeam sig} {p : Assignment sig × CausalEqns sig} :
    p ∈ xiExtPairs T ↔
      p.1 ∈ T.teamComp ∧ ¬ ∃ rt ∈ T, rt.assign = p.1 ∧ rt.eqns.Similar p.2 := by
  classical simp [xiExtPairs]

/-- The `COd`-formula `Ξ^T` defining `{S | ¬ T ≼ S}` for nonempty generalized causal teams `T`. -/
noncomputable def xiExtFormula (T : GenCausalTeam sig) : FormulaCOD sig :=
  .or (chiCardFormula sig (T.cardQuot - 1))
    (.or (thetaFormula T.teamCompᶜ).toCOD
      (FormulaCOD.bigOr sig
        ((xiExtPairs T).map fun p ↦ .and (thetaFormula {p.1}).toCOD (phiEqns p.2).toCOD)))

lemma xiExtFormula_def (T : GenCausalTeam sig) :
    xiExtFormula T =
      .or (chiCardFormula sig (T.cardQuot - 1))
        (.or (thetaFormula T.teamCompᶜ).toCOD
          (FormulaCOD.bigOr sig
            ((xiExtPairs T).map fun p ↦ .and (thetaFormula {p.1}).toCOD (phiEqns p.2).toCOD))) :=
  rfl

/-- The `COd`-formula `Ξ^T := Ξ^{T^g}` for a causal team `T`. -/
noncomputable def xiExtFormulaCT (T : CausalTeam sig) : FormulaCOD sig :=
  xiExtFormula T.toGen

lemma xiExtFormulaCT_def (T : CausalTeam sig) :
    xiExtFormulaCT T = xiExtFormula T.toGen := rfl

private lemma CausalTeam.toGen_nonempty_iff {T : CausalTeam sig} :
    T.toGen.Nonempty ↔ T ≠ .empty := by
  cases T with
  | empty => simp
  | ofNonempty t hne F hrec hcomp =>
    obtain ⟨s, hs⟩ := hne
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, iff_true]
    exact ⟨⟨s, F, hrec, hcomp s hs⟩, mem_toGen_ofNonempty.mpr ⟨hs, rfl⟩⟩

/-- Lemma `LEMNOTSUB` for generalized causal teams: for `T ≠ ∅`, `S ⊨^g Ξ^T ↔ T ⋠ S`. -/
theorem modelsGCT_xiExtFormula {T S : GenCausalTeam sig} (hT : T.Nonempty) :
    (xiExtFormula T).ModelsGCT S ↔ ¬ T.Preceq S := by
  have hpos : 0 < T.cardQuot := GenCausalTeam.cardQuot_pos_iff.mpr hT
  rw [xiExtFormula_def, FormulaCOD.modelsGCT_or]
  constructor
  · rintro ⟨S₀, S₁₂, hU₀, h0, h12⟩
    rw [FormulaCOD.modelsGCT_or] at h12
    obtain ⟨S₁, S₂, hU₁₂, h1, h2⟩ := h12
    rw [modelsGCT_chiCardFormula] at h0
    rw [FormulaCO.modelsGCT_toCOD, modelsGCT_thetaFormula] at h1
    rw [FormulaCOD.modelsGCT_bigOr_map] at h2
    obtain ⟨U, hU₂, hmU⟩ := h2
    have hnot0 : ∃ tg ∈ T, ¬ ({tg} : GenCausalTeam sig).Preceq S₀ := by
      by_contra hall; push Not at hall
      have hle := GenCausalTeam.cardQuot_le_of_forall_singleton_preceq hall
      omega
    obtain ⟨tg, htg, hntg0⟩ := hnot0
    have hntg1 : ¬ ({tg} : GenCausalTeam sig).Preceq S₁ := fun hpre ↦ by
      obtain ⟨rt, hrt, ha, -⟩ := GenCausalTeam.singleton_preceq_iff.mp hpre
      exact h1 (GenCausalTeam.mem_teamComp_iff.mpr ⟨rt, hrt, rfl⟩)
        (ha ▸ GenCausalTeam.mem_teamComp_iff.mpr ⟨tg, htg, rfl⟩)
    have hntg2 : ¬ ({tg} : GenCausalTeam sig).Preceq S₂ := fun hpre ↦ by
      obtain ⟨rt, hrt, ha, hs⟩ := GenCausalTeam.singleton_preceq_iff.mp hpre
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hU₂.symm ▸ hrt)
      have hm := hmU i
      simp only [FormulaCOD.modelsGCT_and, FormulaCO.modelsGCT_toCOD, modelsGCT_thetaFormula,
        modelsGCT_phiEqns] at hm
      have hassign : rt.assign = (xiExtPairs T)[i].1 :=
        hm.1 (GenCausalTeam.mem_teamComp_iff.mpr ⟨rt, hi, rfl⟩)
      exact (mem_xiExtPairs.mp (List.getElem_mem i.isLt)).2
        ⟨tg, htg, ha.symm.trans hassign, hs.symm.trans (hm.2 rt hi)⟩
    intro hpre
    obtain ⟨rt, hrt, ha, hs⟩ := GenCausalTeam.singleton_preceq_iff.mp
      ((GenCausalTeam.preceq_iff_forall_singleton T S).mp hpre tg htg)
    have hmem : rt ∈ S₀ ∪ (S₁ ∪ S₂) := by rwa [hU₁₂, hU₀]
    rcases hmem with hr0 | hr1 | hr2
    · exact hntg0 (GenCausalTeam.singleton_preceq_iff.mpr ⟨rt, hr0, ha, hs⟩)
    · exact hntg1 (GenCausalTeam.singleton_preceq_iff.mpr ⟨rt, hr1, ha, hs⟩)
    · exact hntg2 (GenCausalTeam.singleton_preceq_iff.mpr ⟨rt, hr2, ha, hs⟩)
  · intro hnpre
    let S₀ : GenCausalTeam sig := {st ∈ S | ({st} : GenCausalTeam sig).Preceq T}
    let S₁ : GenCausalTeam sig := {st ∈ S | st.assign ∉ T.teamComp}
    let S₂ : GenCausalTeam sig :=
      {st ∈ S | st.assign ∈ T.teamComp ∧ ¬ ({st} : GenCausalTeam sig).Preceq T}
    have hU : S₀ ∪ (S₁ ∪ S₂) = S := by
      ext st; simp only [Set.mem_union, Set.mem_sep_iff, S₀, S₁, S₂]; tauto
    refine ⟨S₀, S₁ ∪ S₂, hU, ?_, ?_⟩
    · rw [modelsGCT_chiCardFormula]
      have hnS0 : ¬ T.Preceq S₀ := fun ⟨R, hTR, hRS0⟩ ↦ hnpre ⟨R, hTR, hRS0.trans fun _ h ↦ h.1⟩
      have hntg : ∃ tg ∈ T, ¬ ({tg} : GenCausalTeam sig).Preceq S₀ := by
        by_contra hall; push Not at hall
        exact hnS0 ((GenCausalTeam.preceq_iff_forall_singleton T S₀).mpr hall)
      have hS0 : ∀ st ∈ S₀, ({st} : GenCausalTeam sig).Preceq T := by
        intro st hst; dsimp only [S₀] at hst; exact hst.2
      have hlt := GenCausalTeam.cardQuot_lt_of_forall_singleton_preceq hS0 hntg
      omega
    · rw [FormulaCOD.modelsGCT_or]
      refine ⟨S₁, S₂, rfl, ?_, ?_⟩
      · rw [FormulaCO.modelsGCT_toCOD, modelsGCT_thetaFormula]
        rintro _ ⟨st, ⟨_, hnt⟩, rfl⟩; exact hnt
      · rw [FormulaCOD.modelsGCT_bigOr_map]
        refine ⟨fun i ↦ {st ∈ S₂ | st.assign = (xiExtPairs T)[i].1 ∧
          st.eqns = (xiExtPairs T)[i].2}, ?_, fun i ↦ ?_⟩
        · ext st; simp only [Set.mem_iUnion, Set.mem_sep_iff]; constructor
          · rintro ⟨_, hst, _⟩; exact hst
          · intro hst
            have hmem : (st.assign, st.eqns) ∈ xiExtPairs T := mem_xiExtPairs.mpr ⟨hst.2.1,
              fun ⟨rt, hrt, ha, hs⟩ ↦ hst.2.2 (GenCausalTeam.singleton_preceq_iff.mpr
                ⟨rt, hrt, ha, hs⟩)⟩
            obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp hmem
            exact ⟨⟨k, hk⟩, hst, congrArg Prod.fst heq.symm, congrArg Prod.snd heq.symm⟩
        · simp only [FormulaCOD.modelsGCT_and, FormulaCO.modelsGCT_toCOD, modelsGCT_thetaFormula,
            modelsGCT_phiEqns]
          exact ⟨fun _ ⟨st, hst, heq⟩ ↦ heq ▸ hst.2.1,
            fun _ hst ↦ hst.2.2 ▸ CausalEqns.Similar.refl _⟩

/-- Lemma `LEMNOTSUB` for causal teams: for `T ≠ .empty`, `S ⊨^c Ξ^T ↔ T ⋠ S`. -/
theorem modelsCT_xiExtFormula {T S : CausalTeam sig} (hT : T ≠ .empty) :
    (xiExtFormulaCT T).ModelsCT S ↔ ¬ T.Preceq S := by
  rw [xiExtFormulaCT_def, FormulaCOD.modelsCT_iff_modelsGCT_toGen,
    modelsGCT_xiExtFormula (CausalTeam.toGen_nonempty_iff.mpr hT), CausalTeam.preceq_iff_toGen]

/-! ### Expressive Power of `COv` and `COd` (`TEOCHARCODGCT` / `TEOCHARCDU`) -/

namespace GCTClass

/-- A class of generalized causal teams is definable by a `COv`-formula. -/
def DefinableByCOV (K : GCTClass sig) : Prop := ∃ φ : FormulaCOV sig, K = {T | φ.ModelsGCT T}
lemma definableByCOV_def (K : GCTClass sig) :
    K.DefinableByCOV = ∃ φ : FormulaCOV sig, K = {T | φ.ModelsGCT T} := rfl
/-- A class of generalized causal teams is definable by a `COd`-formula. -/
def DefinableByCOD (K : GCTClass sig) : Prop := ∃ φ : FormulaCOD sig, K = {T | φ.ModelsGCT T}
lemma definableByCOD_def (K : GCTClass sig) :
    K.DefinableByCOD = ∃ φ : FormulaCOD sig, K = {T | φ.ModelsGCT T} := rfl

private theorem gct_cod_of_closed {K : GCTClass sig} (hKne : K.Nonempty)
    (hclosed : K.IsDownwardClosed ∧ K.IsEquivClosed) : K.DefinableByCOD := by
  obtain ⟨T₀, hT₀⟩ := hKne
  have hempty : (∅ : GenCausalTeam sig) ∈ K := hclosed.1 (Set.empty_subset T₀) hT₀
  have hpre := (preceq_closed_iff K).mp hclosed
  classical have hfin : ({T : GenCausalTeam sig | T ∉ K}).Finite := Set.toFinite _
  let φ : FormulaCOD sig := FormulaCOD.bigAnd sig (hfin.toFinset.toList.map xiExtFormula)
  refine ⟨φ, ?_⟩
  ext S; simp only [Set.mem_ofPred_eq, φ, FormulaCOD.modelsGCT_bigAnd, List.mem_map,
    Finset.mem_toList, hfin.mem_toFinset, forall_exists_index, and_imp]
  constructor
  · rintro hS _ T hT rfl
    have hTne : T.Nonempty := Set.nonempty_iff_ne_empty.mpr (by rintro rfl; exact hT hempty)
    exact (modelsGCT_xiExtFormula hTne).mpr fun hpreTS ↦ hT (hpre hpreTS hS)
  · intro h; by_contra hSnK
    have hSne : S.Nonempty := Set.nonempty_iff_ne_empty.mpr (by rintro rfl; exact hSnK hempty)
    exact (modelsGCT_xiExtFormula hSne).mp (h _ S hSnK rfl) (GenCausalTeam.Preceq.refl S)

/-- Characterization of `COv`-definable nonempty classes of generalized causal teams. -/
theorem definableByCOV_iff {K : GCTClass sig} (hKne : K.Nonempty) :
    K.DefinableByCOV ↔ K.IsDownwardClosed ∧ K.IsEquivClosed :=
  ⟨fun ⟨φ, hK⟩ ↦ hK ▸ ⟨fun _ _ s hT ↦ φ.modelsGCT_mono s hT,
      fun _ _ hS e ↦ (φ.modelsGCT_equiv e).mp hS⟩,
    fun hc ↦ let ⟨φ, hK⟩ := gct_cod_of_closed hKne hc
      ⟨φ.toCOV, by ext T; simp [hK, FormulaCOD.modelsGCT_toCOV]⟩⟩

/-- Characterization of `COd`-definable nonempty classes of generalized causal teams. -/
theorem definableByCOD_iff {K : GCTClass sig} (hKne : K.Nonempty) :
    K.DefinableByCOD ↔ K.IsDownwardClosed ∧ K.IsEquivClosed :=
  ⟨fun ⟨φ, hK⟩ ↦ hK ▸ ⟨fun _ _ s hT ↦ φ.modelsGCT_mono s hT,
      fun _ _ hS e ↦ (φ.modelsGCT_equiv e).mp hS⟩, gct_cod_of_closed hKne⟩

/-- Expressive equivalence of `COv` and `COd` over generalized causal teams. -/
theorem definableByCOV_iff_definableByCOD (K : GCTClass sig) :
    K.DefinableByCOV ↔ K.DefinableByCOD :=
  ⟨fun ⟨φ, hK⟩ ↦ (definableByCOD_iff ⟨∅, hK ▸ φ.modelsGCT_empty⟩).mpr
      ((definableByCOV_iff ⟨∅, hK ▸ φ.modelsGCT_empty⟩).mp ⟨φ, hK⟩),
    fun ⟨φ, hK⟩ ↦ ⟨φ.toCOV, by ext T; simp [hK, FormulaCOD.modelsGCT_toCOV]⟩⟩

/-- Theorem `TEOCHARCODGCT` (`TEOCHARCDU`) over generalized causal teams: for any nonempty `K`,
downward closure and `≈`-closure, `COv`-definability, and `COd`-definability are equivalent. -/
theorem char_cov_cod {K : GCTClass sig} (hKne : K.Nonempty) :
    ((K.IsDownwardClosed ∧ K.IsEquivClosed) ↔ K.DefinableByCOV) ∧
      ((K.IsDownwardClosed ∧ K.IsEquivClosed) ↔ K.DefinableByCOD) ∧
      (K.DefinableByCOV ↔ K.DefinableByCOD) :=
  ⟨(definableByCOV_iff hKne).symm, (definableByCOD_iff hKne).symm,
    definableByCOV_iff_definableByCOD K⟩
end GCTClass

namespace CTClass
/-- A class of causal teams is definable by a `COv`-formula. -/
def DefinableByCOV (K : CTClass sig) : Prop := ∃ φ : FormulaCOV sig, K = {T | φ.ModelsCT T}
lemma definableByCOV_def (K : CTClass sig) :
    K.DefinableByCOV = ∃ φ : FormulaCOV sig, K = {T | φ.ModelsCT T} := rfl
/-- A class of causal teams is definable by a `COd`-formula. -/
def DefinableByCOD (K : CTClass sig) : Prop := ∃ φ : FormulaCOD sig, K = {T | φ.ModelsCT T}
lemma definableByCOD_def (K : CTClass sig) :
    K.DefinableByCOD = ∃ φ : FormulaCOD sig, K = {T | φ.ModelsCT T} := rfl

private theorem ct_cod_of_closed {K : CTClass sig} (hKne : K.Nonempty)
    (hclosed : K.IsDownwardClosed ∧ K.IsEquivClosed) : K.DefinableByCOD := by
  obtain ⟨T₀, hT₀⟩ := hKne
  have hempty : (CausalTeam.empty : CausalTeam sig) ∈ K :=
    hclosed.1 (CausalTeam.empty_subteam T₀) hT₀
  have hpre := (preceq_closed_iff K).mp hclosed
  classical have hfin : ({T : CausalTeam sig | T ∉ K}).Finite := Set.toFinite _
  let φ : FormulaCOD sig := FormulaCOD.bigAnd sig (hfin.toFinset.toList.map xiExtFormulaCT)
  refine ⟨φ, ?_⟩
  ext S; simp only [Set.mem_ofPred_eq, φ, FormulaCOD.modelsCT_iff_modelsGCT_toGen,
    FormulaCOD.modelsGCT_bigAnd, List.mem_map, Finset.mem_toList, hfin.mem_toFinset,
    forall_exists_index, and_imp]
  constructor
  · rintro hS _ T hT rfl
    have hTne : T ≠ .empty := by rintro rfl; exact hT hempty
    rw [← FormulaCOD.modelsCT_iff_modelsGCT_toGen]
    exact (modelsCT_xiExtFormula hTne).mpr fun hpreTS ↦ hT (hpre hpreTS hS)
  · intro h; by_contra hSnK
    have hSne : S ≠ .empty := by rintro rfl; exact hSnK hempty
    have hSmod := h _ S hSnK rfl
    rw [← FormulaCOD.modelsCT_iff_modelsGCT_toGen] at hSmod
    exact (modelsCT_xiExtFormula hSne).mp hSmod (CausalTeam.Preceq.refl S)

/-- Characterization of `COv`-definable nonempty classes of causal teams. -/
theorem definableByCOV_iff {K : CTClass sig} (hKne : K.Nonempty) :
    K.DefinableByCOV ↔ K.IsDownwardClosed ∧ K.IsEquivClosed :=
  ⟨fun ⟨φ, hK⟩ ↦ hK ▸ ⟨fun _ _ s hT ↦ φ.modelsCT_mono s hT,
      fun _ _ hS e ↦ (φ.modelsCT_equiv e).mp hS⟩,
    fun hc ↦ let ⟨φ, hK⟩ := ct_cod_of_closed hKne hc
      ⟨φ.toCOV, by ext T; simp [hK, FormulaCOD.modelsCT_toCOV]⟩⟩

/-- Characterization of `COd`-definable nonempty classes of causal teams. -/
theorem definableByCOD_iff {K : CTClass sig} (hKne : K.Nonempty) :
    K.DefinableByCOD ↔ K.IsDownwardClosed ∧ K.IsEquivClosed :=
  ⟨fun ⟨φ, hK⟩ ↦ hK ▸ ⟨fun _ _ s hT ↦ φ.modelsCT_mono s hT,
      fun _ _ hS e ↦ (φ.modelsCT_equiv e).mp hS⟩, ct_cod_of_closed hKne⟩

/-- Expressive equivalence of `COv` and `COd` over causal teams. -/
theorem definableByCOV_iff_definableByCOD (K : CTClass sig) :
    K.DefinableByCOV ↔ K.DefinableByCOD :=
  ⟨fun ⟨φ, hK⟩ ↦ (definableByCOD_iff ⟨.empty, hK ▸ φ.modelsCT_empty⟩).mpr
      ((definableByCOV_iff ⟨.empty, hK ▸ φ.modelsCT_empty⟩).mp ⟨φ, hK⟩),
    fun ⟨φ, hK⟩ ↦ ⟨φ.toCOV, by ext T; simp [hK, FormulaCOD.modelsCT_toCOV]⟩⟩

/-- Theorem `TEOCHARCDU` (`TEOCHARCODGCT`) over causal teams: for any nonempty `K`, downward closure
and `≈`-closure, `COv`-definability, and `COd`-definability are equivalent. -/
theorem char_cov_cod {K : CTClass sig} (hKne : K.Nonempty) :
    ((K.IsDownwardClosed ∧ K.IsEquivClosed) ↔ K.DefinableByCOV) ∧
      ((K.IsDownwardClosed ∧ K.IsEquivClosed) ↔ K.DefinableByCOD) ∧
      (K.DefinableByCOV ↔ K.DefinableByCOD) :=
  ⟨(definableByCOV_iff hKne).symm, (definableByCOD_iff hKne).symm,
    definableByCOV_iff_definableByCOD K⟩
end CTClass

end ExpressivityExt
end Papers.arxiv_2201_08750
