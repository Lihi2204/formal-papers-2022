module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fausto Barbero and Fan Yang, "Characterizing counterfactuals and dependencies over causal and
generalized causal teams", arXiv:2201.08750v1 (2022-01-21), https://arxiv.org/abs/2201.08750.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
theorems, and proofs translated and formalized in Lean 4; no endorsement by the original authors or
copyright holders is implied. See README.md. -/

public import Papers.arxiv_2201_08750.SemanticProps

/-!
# Causal Equivalence `≈` and Invariance (`PROPEQUIV`)

Formalizes Section 3.1 of the paper: existence of compatible assignments for recursive equation
systems, causal equivalence `≈` on recursive causal states, generalized causal teams, and causal
teams, and invariance of `CO`, `COv`, and `COd` semantics under `≈` (`PROPEQUIV`).

## Main declarations

- `Papers.arxiv_2201_08750.CausalEqns.IsRecursive.exists_compatible`
- `Papers.arxiv_2201_08750.RecCausalState.Equiv`,
  `Papers.arxiv_2201_08750.GenCausalTeam.Equiv`,
  `Papers.arxiv_2201_08750.CausalTeam.Equiv`
- `Papers.arxiv_2201_08750.FormulaCO.modelsGCT_equiv`,
  `Papers.arxiv_2201_08750.FormulaCOV.modelsGCT_equiv`,
  `Papers.arxiv_2201_08750.FormulaCOD.modelsGCT_equiv`,
  `Papers.arxiv_2201_08750.FormulaCO.modelsCT_equiv`,
  `Papers.arxiv_2201_08750.FormulaCOV.modelsCT_equiv`,
  `Papers.arxiv_2201_08750.FormulaCOD.modelsCT_equiv` (`PROPEQUIV`)

## Source correspondence

- `BarberoYang.tex` (`arXiv:2201.08750v1`):
  - Section : `RecCausalState.Equiv`, `GenCausalTeam.Equiv`,
    `CausalTeam.Equiv`, and Theorem .

## Formalization Notes

None in Section 3.1.
-/

@[expose] public section

open Relation

namespace Papers.arxiv_2201_08750

universe u v

section CausalEquiv
variable {sig : CausalSignature.{u, v}}

/-! ### Existence of Compatible Assignments -/

/-- Construct a compatible assignment for any recursive structural equation system by performing a
trivial intervention from an arbitrary seed assignment. -/
theorem CausalEqns.IsRecursive.exists_compatible {F : CausalEqns sig} (hrec : F.IsRecursive) :
    ∃ s : Assignment sig, F.Compatible s := by
  let s₀ : Assignment sig := fun w ↦ Classical.arbitrary (sig.Ran w)
  refine ⟨interveneAssign F hrec (antToMap []) s₀, fun w hw ↦ ?_⟩
  have hcomp := interveneAssign_compatible F hrec [] s₀ w (by simp [hw])
  rw [interveneEqns_fn_of_mem (by simp [hw])] at hcomp
  exact hcomp

/-! ### Causal Equivalence `≈` on States, Causal Teams, and Generalized Causal Teams -/

/-- Causal equivalence `(s, F) ≈ (t, G)` between recursive causal states: `s = t` and `F ~ G`. -/
def RecCausalState.Equiv (a b : RecCausalState sig) : Prop :=
  a.assign = b.assign ∧ a.eqns.Similar b.eqns

lemma RecCausalState.equiv_def (a b : RecCausalState sig) :
    a.Equiv b = (a.assign = b.assign ∧ a.eqns.Similar b.eqns) := rfl

@[simp] theorem RecCausalState.equiv_iff (a b : RecCausalState sig) :
    a.Equiv b ↔ a.assign = b.assign ∧ a.eqns.Similar b.eqns := .rfl

theorem RecCausalState.Equiv.refl (a : RecCausalState sig) : a.Equiv a :=
  ⟨rfl, CausalEqns.Similar.refl _⟩

theorem RecCausalState.Equiv.symm {a b : RecCausalState sig} (h : a.Equiv b) : b.Equiv a :=
  ⟨h.1.symm, h.2.symm⟩

theorem RecCausalState.Equiv.trans {a b c : RecCausalState sig} (h1 : a.Equiv b)
    (h2 : b.Equiv c) : a.Equiv c :=
  ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

theorem RecCausalState.Equiv.interveneState (ant : List (Σ w : sig.Dom, sig.Ran w))
    {a b : RecCausalState sig} (h : a.Equiv b) :
    (interveneState ant a).Equiv (interveneState ant b) := by
  refine ⟨?_, h.2.interveneEqns ant⟩
  simp only [interveneState_assign]
  rw [← h.1] at *
  exact h.2.interveneAssign_eq a.isRec b.isRec (antToMap ant) a.compat (h.1 ▸ b.compat)

/-- Causal equivalence `S ≈ T` between generalized causal teams: `(S^F)^- = (T^F)^-` for all
`F : CausalEqns sig`. -/
def GenCausalTeam.Equiv (S T : GenCausalTeam sig) : Prop :=
  ∀ F : CausalEqns sig, (S.slice F).teamComp = (T.slice F).teamComp

lemma GenCausalTeam.equiv_def (S T : GenCausalTeam sig) :
    S.Equiv T = ∀ F : CausalEqns sig, (S.slice F).teamComp = (T.slice F).teamComp := rfl

@[simp] theorem GenCausalTeam.equiv_iff (S T : GenCausalTeam sig) :
    S.Equiv T ↔ ∀ F : CausalEqns sig, (S.slice F).teamComp = (T.slice F).teamComp := .rfl

theorem GenCausalTeam.Equiv.refl (T : GenCausalTeam sig) : T.Equiv T := fun _ ↦ rfl

theorem GenCausalTeam.Equiv.symm {S T : GenCausalTeam sig} (h : S.Equiv T) : T.Equiv S :=
  fun F ↦ (h F).symm

theorem GenCausalTeam.Equiv.trans {R S T : GenCausalTeam sig} (h1 : R.Equiv S) (h2 : S.Equiv T) :
    R.Equiv T :=
  fun F ↦ (h1 F).trans (h2 F)

theorem GenCausalTeam.equiv_iff_forall_exists (S T : GenCausalTeam sig) :
    S.Equiv T ↔
      (∀ a ∈ S, ∃ b ∈ T, a.Equiv b) ∧ (∀ b ∈ T, ∃ a ∈ S, a.Equiv b) := by
  constructor
  · intro h
    constructor
    · intro a ha
      have ha_mem : a.assign ∈ (S.slice a.eqns).teamComp :=
        mem_teamComp_iff.mpr ⟨a, mem_slice_iff.mpr ⟨ha, CausalEqns.Similar.refl _⟩, rfl⟩
      rw [h a.eqns, mem_teamComp_iff] at ha_mem
      obtain ⟨b, hb, hba⟩ := ha_mem
      rw [mem_slice_iff] at hb
      exact ⟨b, hb.1, hba.symm, hb.2.symm⟩
    · intro b hb
      have hb_mem : b.assign ∈ (T.slice b.eqns).teamComp :=
        mem_teamComp_iff.mpr ⟨b, mem_slice_iff.mpr ⟨hb, CausalEqns.Similar.refl _⟩, rfl⟩
      rw [← h b.eqns, mem_teamComp_iff] at hb_mem
      obtain ⟨a, ha, hab⟩ := hb_mem
      rw [mem_slice_iff] at ha
      exact ⟨a, ha.1, hab, ha.2⟩
  · rintro ⟨hST, hTS⟩ F
    ext s
    simp only [mem_teamComp_iff, mem_slice_iff]
    constructor
    · rintro ⟨a, ⟨ha, haF⟩, rfl⟩
      obtain ⟨b, hb, hba, hbF⟩ := hST a ha
      exact ⟨b, ⟨hb, hbF.symm.trans haF⟩, hba.symm⟩
    · rintro ⟨b, ⟨hb, hbF⟩, rfl⟩
      obtain ⟨a, ha, hab, haF⟩ := hTS b hb
      exact ⟨a, ⟨ha, haF.trans hbF⟩, hab⟩

theorem GenCausalTeam.Equiv.teamComp_eq {S T : GenCausalTeam sig} (h : S.Equiv T) :
    S.teamComp = T.teamComp := by
  have h1 := (equiv_iff_forall_exists S T).mp h
  ext s
  simp only [mem_teamComp_iff]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨b, hb, hba, _⟩ := h1.1 a ha
    exact ⟨b, hb, hba.symm⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨a, ha, hab, _⟩ := h1.2 b hb
    exact ⟨a, ha, hab⟩

theorem GenCausalTeam.equiv_singleton_iff (a b : RecCausalState sig) :
    ({a} : GenCausalTeam sig).Equiv {b} ↔ a.Equiv b := by
  rw [equiv_iff_forall_exists]
  simp only [Set.mem_singleton_iff, forall_eq, exists_eq_left]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h⟩⟩

theorem GenCausalTeam.equiv_empty_iff {T : GenCausalTeam sig} :
    T.Equiv ∅ ↔ T = ∅ := by
  rw [equiv_iff_forall_exists]
  simp [Set.eq_empty_iff_forall_notMem]

theorem GenCausalTeam.Equiv.union {S₁ S₂ T₁ T₂ : GenCausalTeam sig}
    (h1 : S₁.Equiv T₁) (h2 : S₂.Equiv T₂) : (S₁ ∪ S₂).Equiv (T₁ ∪ T₂) := by
  intro F
  simp only [slice_union, teamComp_union, h1 F, h2 F]

theorem GenCausalTeam.Equiv.interveneGenCausalTeam
    (ant : List (Σ w : sig.Dom, sig.Ran w)) {S T : GenCausalTeam sig} (h : S.Equiv T) :
    (interveneGenCausalTeam ant S).Equiv (interveneGenCausalTeam ant T) := by
  have h1 := (equiv_iff_forall_exists S T).mp h
  rw [equiv_iff_forall_exists]
  constructor
  · rintro _ ⟨a, ha, rfl⟩
    obtain ⟨b, hb, hab⟩ := h1.1 a ha
    exact ⟨interveneState ant b, ⟨b, hb, rfl⟩, hab.interveneState ant⟩
  · rintro _ ⟨b, hb, rfl⟩
    obtain ⟨a, ha, hab⟩ := h1.2 b hb
    exact ⟨interveneState ant a, ⟨a, ha, rfl⟩, hab.interveneState ant⟩

/-- Causal equivalence `S ≈ T` between causal teams: `(S^g) ≈ (T^g)`. -/
def CausalTeam.Equiv (S T : CausalTeam sig) : Prop :=
  S.toGen.Equiv T.toGen

lemma CausalTeam.equiv_def (S T : CausalTeam sig) : S.Equiv T = S.toGen.Equiv T.toGen := rfl

theorem CausalTeam.equiv_iff_ofNonempty {s t : Set (Assignment sig)}
    {hs : s.Nonempty} {ht : t.Nonempty} {F G : CausalEqns sig}
    {hFr : F.IsRecursive} {hGr : G.IsRecursive}
    {hFc : ∀ a ∈ s, F.Compatible a} {hGc : ∀ b ∈ t, G.Compatible b} :
    (CausalTeam.ofNonempty s hs F hFr hFc).Equiv (CausalTeam.ofNonempty t ht G hGr hGc) ↔
      s = t ∧ F.Similar G := by
  rw [equiv_def, GenCausalTeam.equiv_iff_forall_exists]
  constructor
  · rintro ⟨h1, h2⟩
    have hsim : F.Similar G := by
      obtain ⟨a₀, ha₀⟩ := hs
      obtain ⟨b, hb, -, hbF⟩ := h1 ⟨a₀, F, hFr, hFc a₀ ha₀⟩ (mem_toGen_ofNonempty.mpr ⟨ha₀, rfl⟩)
      exact (mem_toGen_ofNonempty.mp hb).2 ▸ hbF
    refine ⟨Set.Subset.antisymm ?_ ?_, hsim⟩
    · intro a ha
      obtain ⟨b, hb, hab, -⟩ := h1 ⟨a, F, hFr, hFc a ha⟩ (mem_toGen_ofNonempty.mpr ⟨ha, rfl⟩)
      dsimp only at hab
      rw [hab]
      exact (mem_toGen_ofNonempty.mp hb).1
    · intro b hb
      obtain ⟨a, ha, hab, -⟩ := h2 ⟨b, G, hGr, hGc b hb⟩ (mem_toGen_ofNonempty.mpr ⟨hb, rfl⟩)
      dsimp only at hab
      rw [← hab]
      exact (mem_toGen_ofNonempty.mp ha).1
  · rintro ⟨rfl, hsim⟩
    constructor
    · intro a ha
      rw [mem_toGen_ofNonempty] at ha
      refine ⟨⟨a.assign, G, hGr, hGc a.assign ha.1⟩, mem_toGen_ofNonempty.mpr ⟨ha.1, rfl⟩,
        rfl, ha.2 ▸ hsim⟩
    · intro b hb
      rw [mem_toGen_ofNonempty] at hb
      refine ⟨⟨b.assign, F, hFr, hFc b.assign hb.1⟩, mem_toGen_ofNonempty.mpr ⟨hb.1, rfl⟩,
        rfl, hb.2 ▸ hsim⟩

/-! ### Invariance under Causal Equivalence (`PROPEQUIV`) -/

private theorem or_modelsGCT_equiv {S T : GenCausalTeam sig} (hST : S.Equiv T)
    {m₁ m₂ : GenCausalTeam sig → Prop}
    (ih1 : ∀ {U V : GenCausalTeam sig}, U.Equiv V → (m₁ U ↔ m₁ V))
    (ih2 : ∀ {U V : GenCausalTeam sig}, U.Equiv V → (m₂ U ↔ m₂ V)) :
    (∃ S₁ S₂ : GenCausalTeam sig, S₁ ∪ S₂ = S ∧ m₁ S₁ ∧ m₂ S₂) →
    (∃ T₁ T₂ : GenCausalTeam sig, T₁ ∪ T₂ = T ∧ m₁ T₁ ∧ m₂ T₂) := by
  rintro ⟨S₁, S₂, hU, h1, h2⟩
  have he := (GenCausalTeam.equiv_iff_forall_exists S T).mp hST
  let T₁ : GenCausalTeam sig := {st ∈ T | ∃ st₀ ∈ S₁, st.Equiv st₀}
  let T₂ : GenCausalTeam sig := {st ∈ T | ∃ st₀ ∈ S₂, st.Equiv st₀}
  have hS1_eq_T1 : S₁.Equiv T₁ := by
    rw [GenCausalTeam.equiv_iff_forall_exists]
    constructor
    · intro st₀ hst₀
      have hstS : st₀ ∈ S := hU ▸ Set.subset_union_left hst₀
      obtain ⟨st, hstT, heq⟩ := he.1 st₀ hstS
      exact ⟨st, ⟨hstT, st₀, hst₀, heq.symm⟩, heq⟩
    · rintro st ⟨_, st₀, hst₀, heq⟩
      exact ⟨st₀, hst₀, heq.symm⟩
  have hS2_eq_T2 : S₂.Equiv T₂ := by
    rw [GenCausalTeam.equiv_iff_forall_exists]
    constructor
    · intro st₀ hst₀
      have hstS : st₀ ∈ S := hU ▸ Set.subset_union_right hst₀
      obtain ⟨st, hstT, heq⟩ := he.1 st₀ hstS
      exact ⟨st, ⟨hstT, st₀, hst₀, heq.symm⟩, heq⟩
    · rintro st ⟨_, st₀, hst₀, heq⟩
      exact ⟨st₀, hst₀, heq.symm⟩
  refine ⟨T₁, T₂, ?_, (ih1 hS1_eq_T1).mp h1, (ih2 hS2_eq_T2).mp h2⟩
  ext st
  simp only [Set.mem_union, Set.mem_ofPred_eq, T₁, T₂]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · intro hst
    obtain ⟨st₀, hst₀, heq⟩ := he.2 st hst
    have hmem : st₀ ∈ S₁ ∪ S₂ := hU.symm ▸ hst₀
    exact hmem.elim (fun h1' ↦ Or.inl ⟨hst, st₀, h1', heq.symm⟩)
      (fun h2' ↦ Or.inr ⟨hst, st₀, h2', heq.symm⟩)

private theorem equiv_modelsGCT_of_or {S T : GenCausalTeam sig} (hST : S.Equiv T)
    {m₁ m₂ : GenCausalTeam sig → Prop}
    (ih1 : ∀ {U V : GenCausalTeam sig}, U.Equiv V → (m₁ U ↔ m₁ V))
    (ih2 : ∀ {U V : GenCausalTeam sig}, U.Equiv V → (m₂ U ↔ m₂ V)) :
    (∃ S₁ S₂ : GenCausalTeam sig, S₁ ∪ S₂ = S ∧ m₁ S₁ ∧ m₂ S₂) ↔
    (∃ T₁ T₂ : GenCausalTeam sig, T₁ ∪ T₂ = T ∧ m₁ T₁ ∧ m₂ T₂) :=
  ⟨or_modelsGCT_equiv hST ih1 ih2, or_modelsGCT_equiv hST.symm ih1 ih2⟩

/-- Theorem `PROPEQUIV` for `FormulaCO` over generalized causal teams: `S ≈ T` implies
`S ⊨^g α ↔ T ⊨^g α`. -/
theorem FormulaCO.modelsGCT_equiv {α : FormulaCO sig} {S T : GenCausalTeam sig} (hST : S.Equiv T) :
    α.ModelsGCT S ↔ α.ModelsGCT T := by
  induction α generalizing S T with
  | eq w x =>
    have htc := hST.teamComp_eq
    simp only [modelsGCT_eq]
    constructor
    · intro h st hst
      have hs : st.assign ∈ S.teamComp := htc ▸ (GenCausalTeam.mem_teamComp_iff.mpr ⟨st, hst, rfl⟩)
      obtain ⟨st₀, hst₀, ha⟩ := GenCausalTeam.mem_teamComp_iff.mp hs
      exact ha ▸ h st₀ hst₀
    · intro h st hst
      have hs : st.assign ∈ T.teamComp :=
        htc.symm ▸ (GenCausalTeam.mem_teamComp_iff.mpr ⟨st, hst, rfl⟩)
      obtain ⟨st₀, hst₀, ha⟩ := GenCausalTeam.mem_teamComp_iff.mp hs
      exact ha ▸ h st₀ hst₀
  | neg α ih =>
    have he := (GenCausalTeam.equiv_iff_forall_exists S T).mp hST
    simp only [modelsGCT_neg]
    constructor
    · intro h st hst
      obtain ⟨st₀, hst₀, ha⟩ := he.2 st hst
      rw [← ih ((GenCausalTeam.equiv_singleton_iff st₀ st).mpr ha)]
      exact h st₀ hst₀
    · intro h st hst
      obtain ⟨st₀, hst₀, ha⟩ := he.1 st hst
      rw [ih ((GenCausalTeam.equiv_singleton_iff st st₀).mpr ha)]
      exact h st₀ hst₀
  | and _ _ ih1 ih2 => simp only [modelsGCT_and, ih1 hST, ih2 hST]
  | or _ _ ih1 ih2 => exact equiv_modelsGCT_of_or hST ih1 ih2
  | cf ant _ ih =>
    simp only [modelsGCT_cf]
    exact forall_congr' fun _ ↦ ih (hST.interveneGenCausalTeam ant)

/-- Theorem `PROPEQUIV` for `FormulaCOV` over generalized causal teams. -/
theorem FormulaCOV.modelsGCT_equiv {φ : FormulaCOV sig} {S T : GenCausalTeam sig}
    (hST : S.Equiv T) : φ.ModelsGCT S ↔ φ.ModelsGCT T := by
  induction φ generalizing S T with
  | eq w x =>
    exact show FormulaCO.ModelsGCT S (.eq w x) ↔ FormulaCO.ModelsGCT T (.eq w x) from
      FormulaCO.modelsGCT_equiv hST
  | neg α =>
    exact show FormulaCO.ModelsGCT S (.neg α) ↔ FormulaCO.ModelsGCT T (.neg α) from
      FormulaCO.modelsGCT_equiv hST
  | and _ _ ih1 ih2 => simp only [modelsGCT_and, ih1 hST, ih2 hST]
  | or _ _ ih1 ih2 => exact equiv_modelsGCT_of_or hST ih1 ih2
  | vvee _ _ ih1 ih2 => simp only [modelsGCT_vvee, ih1 hST, ih2 hST]
  | cf ant _ ih =>
    simp only [modelsGCT_cf]
    exact forall_congr' fun _ ↦ ih (hST.interveneGenCausalTeam ant)

/-- Theorem `PROPEQUIV` for `FormulaCOD` over generalized causal teams. -/
theorem FormulaCOD.modelsGCT_equiv {φ : FormulaCOD sig} {S T : GenCausalTeam sig}
    (hST : S.Equiv T) : φ.ModelsGCT S ↔ φ.ModelsGCT T := by
  rw [← FormulaCOD.modelsGCT_toCOV, ← FormulaCOD.modelsGCT_toCOV]
  exact FormulaCOV.modelsGCT_equiv hST

/-- Theorem `PROPEQUIV` for `FormulaCO`, `FormulaCOV`, and `FormulaCOD` over causal teams. -/
theorem FormulaCO.modelsCT_equiv {α : FormulaCO sig} {S T : CausalTeam sig} (hST : S.Equiv T) :
    α.ModelsCT S ↔ α.ModelsCT T := by
  rw [modelsCT_iff_modelsGCT_toGen, modelsCT_iff_modelsGCT_toGen]
  exact modelsGCT_equiv hST

theorem FormulaCOV.modelsCT_equiv {φ : FormulaCOV sig} {S T : CausalTeam sig} (hST : S.Equiv T) :
    φ.ModelsCT S ↔ φ.ModelsCT T := by
  rw [modelsCT_iff_modelsGCT_toGen, modelsCT_iff_modelsGCT_toGen]
  exact modelsGCT_equiv hST

theorem FormulaCOD.modelsCT_equiv {φ : FormulaCOD sig} {S T : CausalTeam sig} (hST : S.Equiv T) :
    φ.ModelsCT S ↔ φ.ModelsCT T := by
  rw [modelsCT_iff_modelsGCT_toGen, modelsCT_iff_modelsGCT_toGen]
  exact modelsGCT_equiv hST

end CausalEquiv

end Papers.arxiv_2201_08750
