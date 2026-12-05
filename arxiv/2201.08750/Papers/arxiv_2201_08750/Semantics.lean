module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fausto Barbero and Fan Yang, "Characterizing counterfactuals and dependencies over causal and
generalized causal teams", arXiv:2201.08750v1 (2022-01-21), https://arxiv.org/abs/2201.08750.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
theorems, and proofs translated and formalized in Lean 4; no endorsement by the original authors or
copyright holders is implied. See README.md. -/

public import Papers.arxiv_2201_08750.Syntax

/-!
# Team Semantics over Causal Teams and Generalized Causal Teams

Defines causal team semantics (`ModelsCT`) and generalized causal team semantics (`ModelsGCT`) for
`CO`, `COv`, and `COd`, establishes the correspondence between `ModelsCT` and `ModelsGCT`
(`LEMIDENTIFY` and `gct_sem_cons_2_ct`), and proves the empty-team, downward-closure, union-closure,
and flatness properties (`TEOGENDW`).

## Main declarations

- `Papers.arxiv_2201_08750.FormulaCO.ModelsGCT`, `Papers.arxiv_2201_08750.FormulaCO.ModelsCT`
- `Papers.arxiv_2201_08750.FormulaCOV.ModelsGCT`, `Papers.arxiv_2201_08750.FormulaCOV.ModelsCT`
- `Papers.arxiv_2201_08750.FormulaCOD.ModelsGCT`, `Papers.arxiv_2201_08750.FormulaCOD.ModelsCT`
- `Papers.arxiv_2201_08750.FormulaCO.SemEntailsGCT`,
  `Papers.arxiv_2201_08750.FormulaCO.SemEntailsCT`,
  `Papers.arxiv_2201_08750.FormulaCOV.SemEntailsGCT`,
  `Papers.arxiv_2201_08750.FormulaCOV.SemEntailsCT`,
  `Papers.arxiv_2201_08750.FormulaCOD.SemEntailsGCT`,
  `Papers.arxiv_2201_08750.FormulaCOD.SemEntailsCT`
- `Papers.arxiv_2201_08750.FormulaCOV.modelsCT_iff_modelsGCT_toGen`,
  `Papers.arxiv_2201_08750.FormulaCOD.modelsCT_iff_modelsGCT_toGen`,
  `Papers.arxiv_2201_08750.FormulaCO.modelsGCT_mono`,
  `Papers.arxiv_2201_08750.FormulaCO.modelsGCT_union`,
  `Papers.arxiv_2201_08750.FormulaCO.modelsGCT_iff_singleton`,
  `Papers.arxiv_2201_08750.FormulaCO.modelsCT_iff_singleton`,
  `Papers.arxiv_2201_08750.FormulaCO.semEntailsGCT_iff_semEntailsCT`

## Source correspondence

- `BarberoYang.tex` (`arXiv:2201.08750v1`):
  - Section , Definition : `ModelsCT`, entailment, and
    equivalence.
  - Section : `ModelsGCT`, Theorem , Lemma
    , and Corollary .

## Formalization Notes

None in the semantic definitions, `LEMIDENTIFY`, `TEOGENDW`, or `gct_sem_cons_2_ct`.
-/

@[expose] public section

open Relation

namespace Papers.arxiv_2201_08750

universe u v

section Semantics
variable {sig : CausalSignature.{u, v}}

/-! ### Generalized and Causal Team Satisfaction -/

/-- Satisfaction `T ⊨^g α` for `FormulaCO` over a generalized causal team `T`. -/
def FormulaCO.ModelsGCT (T : GenCausalTeam sig) : FormulaCO sig → Prop
  | .eq w x => ∀ st ∈ T, st.assign w = x
  | .neg α => ∀ st ∈ T, ¬ α.ModelsGCT {st}
  | .and α β => α.ModelsGCT T ∧ β.ModelsGCT T
  | .or α β => ∃ T₁ T₂ : GenCausalTeam sig, T₁ ∪ T₂ = T ∧ α.ModelsGCT T₁ ∧ β.ModelsGCT T₂
  | .cf ant α => IsConsistentAnt ant → α.ModelsGCT (interveneGenCausalTeam ant T)

/-- Satisfaction `T ⊨^c α` for `FormulaCO` over a causal team `T`. -/
def FormulaCO.ModelsCT (T : CausalTeam sig) : FormulaCO sig → Prop
  | .eq w x => ∀ s ∈ T.teamComp, s w = x
  | .neg α => ∀ (s : Assignment sig) (hs : s ∈ T.teamComp),
      match T with
      | .empty => True
      | .ofNonempty _ _ F hrec hcomp => ¬ α.ModelsCT (CausalTeam.singleton s F hrec (hcomp s hs))
  | .and α β => α.ModelsCT T ∧ β.ModelsCT T
  | .or α β => ∃ T₁ T₂ : CausalTeam sig,
      T₁.Subteam T ∧ T₂.Subteam T ∧ T₁.teamComp ∪ T₂.teamComp = T.teamComp ∧
      α.ModelsCT T₁ ∧ β.ModelsCT T₂
  | .cf ant α => IsConsistentAnt ant → α.ModelsCT (interveneCausalTeam ant T)

/-- Satisfaction `T ⊨^g φ` for `FormulaCOV` over a generalized causal team `T`. -/
def FormulaCOV.ModelsGCT (T : GenCausalTeam sig) : FormulaCOV sig → Prop
  | .eq w x => ∀ st ∈ T, st.assign w = x
  | .neg α => ∀ st ∈ T, ¬ α.ModelsGCT {st}
  | .and φ ψ => φ.ModelsGCT T ∧ ψ.ModelsGCT T
  | .or φ ψ => ∃ T₁ T₂ : GenCausalTeam sig, T₁ ∪ T₂ = T ∧ φ.ModelsGCT T₁ ∧ ψ.ModelsGCT T₂
  | .vvee φ ψ => φ.ModelsGCT T ∨ ψ.ModelsGCT T
  | .cf ant φ => IsConsistentAnt ant → φ.ModelsGCT (interveneGenCausalTeam ant T)

/-- Satisfaction `T ⊨^c φ` for `FormulaCOV` over a causal team `T`. -/
def FormulaCOV.ModelsCT (T : CausalTeam sig) : FormulaCOV sig → Prop
  | .eq w x => ∀ s ∈ T.teamComp, s w = x
  | .neg α => ∀ (s : Assignment sig) (hs : s ∈ T.teamComp),
      match T with
      | .empty => True
      | .ofNonempty _ _ F hrec hcomp => ¬ α.ModelsCT (CausalTeam.singleton s F hrec (hcomp s hs))
  | .and φ ψ => φ.ModelsCT T ∧ ψ.ModelsCT T
  | .or φ ψ => ∃ T₁ T₂ : CausalTeam sig,
      T₁.Subteam T ∧ T₂.Subteam T ∧ T₁.teamComp ∪ T₂.teamComp = T.teamComp ∧
      φ.ModelsCT T₁ ∧ ψ.ModelsCT T₂
  | .vvee φ ψ => φ.ModelsCT T ∨ ψ.ModelsCT T
  | .cf ant φ => IsConsistentAnt ant → φ.ModelsCT (interveneCausalTeam ant T)

/-- Satisfaction `T ⊨^g φ` for `FormulaCOD` over a generalized causal team `T`. -/
def FormulaCOD.ModelsGCT (T : GenCausalTeam sig) : FormulaCOD sig → Prop
  | .eq w x => ∀ st ∈ T, st.assign w = x
  | .dep xs y => ∀ st₁ ∈ T, ∀ st₂ ∈ T, (∀ w ∈ xs, st₁.assign w = st₂.assign w) →
      st₁.assign y = st₂.assign y
  | .neg α => ∀ st ∈ T, ¬ α.ModelsGCT {st}
  | .and φ ψ => φ.ModelsGCT T ∧ ψ.ModelsGCT T
  | .or φ ψ => ∃ T₁ T₂ : GenCausalTeam sig, T₁ ∪ T₂ = T ∧ φ.ModelsGCT T₁ ∧ ψ.ModelsGCT T₂
  | .cf ant φ => IsConsistentAnt ant → φ.ModelsGCT (interveneGenCausalTeam ant T)

/-- Satisfaction `T ⊨^c φ` for `FormulaCOD` over a causal team `T`. -/
def FormulaCOD.ModelsCT (T : CausalTeam sig) : FormulaCOD sig → Prop
  | .eq w x => ∀ s ∈ T.teamComp, s w = x
  | .dep xs y => ∀ s₁ ∈ T.teamComp, ∀ s₂ ∈ T.teamComp, (∀ w ∈ xs, s₁ w = s₂ w) →
      s₁ y = s₂ y
  | .neg α => ∀ (s : Assignment sig) (hs : s ∈ T.teamComp),
      match T with
      | .empty => True
      | .ofNonempty _ _ F hrec hcomp => ¬ α.ModelsCT (CausalTeam.singleton s F hrec (hcomp s hs))
  | .and φ ψ => φ.ModelsCT T ∧ ψ.ModelsCT T
  | .or φ ψ => ∃ T₁ T₂ : CausalTeam sig,
      T₁.Subteam T ∧ T₂.Subteam T ∧ T₁.teamComp ∪ T₂.teamComp = T.teamComp ∧
      φ.ModelsCT T₁ ∧ ψ.ModelsCT T₂
  | .cf ant φ => IsConsistentAnt ant → φ.ModelsCT (interveneCausalTeam ant T)

@[simp] theorem FormulaCO.modelsGCT_eq (T : GenCausalTeam sig) (w : sig.Dom) (x : sig.Ran w) :
    (FormulaCO.eq w x).ModelsGCT T ↔ ∀ st ∈ T, st.assign w = x := .rfl

@[simp] theorem FormulaCO.modelsGCT_neg (T : GenCausalTeam sig) (α : FormulaCO sig) :
    (FormulaCO.neg α).ModelsGCT T ↔ ∀ st ∈ T, ¬ α.ModelsGCT {st} := .rfl

@[simp] theorem FormulaCO.modelsGCT_and (T : GenCausalTeam sig) (α β : FormulaCO sig) :
    (FormulaCO.and α β).ModelsGCT T ↔ α.ModelsGCT T ∧ β.ModelsGCT T := .rfl

@[simp] theorem FormulaCO.modelsGCT_or (T : GenCausalTeam sig) (α β : FormulaCO sig) :
    (FormulaCO.or α β).ModelsGCT T ↔
      ∃ T₁ T₂ : GenCausalTeam sig, T₁ ∪ T₂ = T ∧ α.ModelsGCT T₁ ∧ β.ModelsGCT T₂ := .rfl

@[simp] theorem FormulaCO.modelsGCT_cf (T : GenCausalTeam sig)
    (ant : List (Σ w : sig.Dom, sig.Ran w)) (α : FormulaCO sig) :
    (FormulaCO.cf ant α).ModelsGCT T ↔
      (IsConsistentAnt ant → α.ModelsGCT (interveneGenCausalTeam ant T)) := .rfl

@[simp] theorem FormulaCO.modelsCT_eq (T : CausalTeam sig) (w : sig.Dom) (x : sig.Ran w) :
    (FormulaCO.eq w x).ModelsCT T ↔ ∀ s ∈ T.teamComp, s w = x := .rfl

@[simp] theorem FormulaCO.modelsCT_and (T : CausalTeam sig) (α β : FormulaCO sig) :
    (FormulaCO.and α β).ModelsCT T ↔ α.ModelsCT T ∧ β.ModelsCT T := .rfl

@[simp] theorem FormulaCO.modelsCT_or (T : CausalTeam sig) (α β : FormulaCO sig) :
    (FormulaCO.or α β).ModelsCT T ↔
      ∃ T₁ T₂ : CausalTeam sig, T₁.Subteam T ∧ T₂.Subteam T ∧
        T₁.teamComp ∪ T₂.teamComp = T.teamComp ∧ α.ModelsCT T₁ ∧ β.ModelsCT T₂ := .rfl

@[simp] theorem FormulaCO.modelsCT_cf (T : CausalTeam sig)
    (ant : List (Σ w : sig.Dom, sig.Ran w)) (α : FormulaCO sig) :
    (FormulaCO.cf ant α).ModelsCT T ↔
      (IsConsistentAnt ant → α.ModelsCT (interveneCausalTeam ant T)) := .rfl

@[simp] theorem FormulaCOV.modelsGCT_eq (T : GenCausalTeam sig) (w : sig.Dom) (x : sig.Ran w) :
    (FormulaCOV.eq w x).ModelsGCT T ↔ ∀ st ∈ T, st.assign w = x := .rfl

@[simp] theorem FormulaCOV.modelsGCT_neg (T : GenCausalTeam sig) (α : FormulaCO sig) :
    (FormulaCOV.neg α).ModelsGCT T ↔ ∀ st ∈ T, ¬ α.ModelsGCT {st} := .rfl

@[simp] theorem FormulaCOV.modelsGCT_and (T : GenCausalTeam sig) (φ ψ : FormulaCOV sig) :
    (FormulaCOV.and φ ψ).ModelsGCT T ↔ φ.ModelsGCT T ∧ ψ.ModelsGCT T := .rfl

@[simp] theorem FormulaCOV.modelsGCT_or (T : GenCausalTeam sig) (φ ψ : FormulaCOV sig) :
    (FormulaCOV.or φ ψ).ModelsGCT T ↔
      ∃ T₁ T₂ : GenCausalTeam sig, T₁ ∪ T₂ = T ∧ φ.ModelsGCT T₁ ∧ ψ.ModelsGCT T₂ := .rfl

@[simp] theorem FormulaCOV.modelsGCT_vvee (T : GenCausalTeam sig) (φ ψ : FormulaCOV sig) :
    (FormulaCOV.vvee φ ψ).ModelsGCT T ↔ φ.ModelsGCT T ∨ ψ.ModelsGCT T := .rfl

@[simp] theorem FormulaCOV.modelsGCT_cf (T : GenCausalTeam sig)
    (ant : List (Σ w : sig.Dom, sig.Ran w)) (φ : FormulaCOV sig) :
    (FormulaCOV.cf ant φ).ModelsGCT T ↔
      (IsConsistentAnt ant → φ.ModelsGCT (interveneGenCausalTeam ant T)) := .rfl

@[simp] theorem FormulaCOV.modelsCT_eq (T : CausalTeam sig) (w : sig.Dom) (x : sig.Ran w) :
    (FormulaCOV.eq w x).ModelsCT T ↔ ∀ s ∈ T.teamComp, s w = x := .rfl

@[simp] theorem FormulaCOV.modelsCT_and (T : CausalTeam sig) (φ ψ : FormulaCOV sig) :
    (FormulaCOV.and φ ψ).ModelsCT T ↔ φ.ModelsCT T ∧ ψ.ModelsCT T := .rfl

@[simp] theorem FormulaCOV.modelsCT_or (T : CausalTeam sig) (φ ψ : FormulaCOV sig) :
    (FormulaCOV.or φ ψ).ModelsCT T ↔
      ∃ T₁ T₂ : CausalTeam sig, T₁.Subteam T ∧ T₂.Subteam T ∧
        T₁.teamComp ∪ T₂.teamComp = T.teamComp ∧ φ.ModelsCT T₁ ∧ ψ.ModelsCT T₂ := .rfl

@[simp] theorem FormulaCOV.modelsCT_vvee (T : CausalTeam sig) (φ ψ : FormulaCOV sig) :
    (FormulaCOV.vvee φ ψ).ModelsCT T ↔ φ.ModelsCT T ∨ ψ.ModelsCT T := .rfl

@[simp] theorem FormulaCOV.modelsCT_cf (T : CausalTeam sig)
    (ant : List (Σ w : sig.Dom, sig.Ran w)) (φ : FormulaCOV sig) :
    (FormulaCOV.cf ant φ).ModelsCT T ↔
      (IsConsistentAnt ant → φ.ModelsCT (interveneCausalTeam ant T)) := .rfl

@[simp] theorem FormulaCOD.modelsGCT_eq (T : GenCausalTeam sig) (w : sig.Dom) (x : sig.Ran w) :
    (FormulaCOD.eq w x).ModelsGCT T ↔ ∀ st ∈ T, st.assign w = x := .rfl

@[simp] theorem FormulaCOD.modelsGCT_dep (T : GenCausalTeam sig) (xs : List sig.Dom)
    (y : sig.Dom) :
    (FormulaCOD.dep xs y).ModelsGCT T ↔
      ∀ st₁ ∈ T, ∀ st₂ ∈ T, (∀ w ∈ xs, st₁.assign w = st₂.assign w) →
        st₁.assign y = st₂.assign y := .rfl

@[simp] theorem FormulaCOD.modelsGCT_neg (T : GenCausalTeam sig) (α : FormulaCO sig) :
    (FormulaCOD.neg α).ModelsGCT T ↔ ∀ st ∈ T, ¬ α.ModelsGCT {st} := .rfl

@[simp] theorem FormulaCOD.modelsGCT_and (T : GenCausalTeam sig) (φ ψ : FormulaCOD sig) :
    (FormulaCOD.and φ ψ).ModelsGCT T ↔ φ.ModelsGCT T ∧ ψ.ModelsGCT T := .rfl

@[simp] theorem FormulaCOD.modelsGCT_or (T : GenCausalTeam sig) (φ ψ : FormulaCOD sig) :
    (FormulaCOD.or φ ψ).ModelsGCT T ↔
      ∃ T₁ T₂ : GenCausalTeam sig, T₁ ∪ T₂ = T ∧ φ.ModelsGCT T₁ ∧ ψ.ModelsGCT T₂ := .rfl

@[simp] theorem FormulaCOD.modelsGCT_cf (T : GenCausalTeam sig)
    (ant : List (Σ w : sig.Dom, sig.Ran w)) (φ : FormulaCOD sig) :
    (FormulaCOD.cf ant φ).ModelsGCT T ↔
      (IsConsistentAnt ant → φ.ModelsGCT (interveneGenCausalTeam ant T)) := .rfl

@[simp] theorem FormulaCOD.modelsCT_eq (T : CausalTeam sig) (w : sig.Dom) (x : sig.Ran w) :
    (FormulaCOD.eq w x).ModelsCT T ↔ ∀ s ∈ T.teamComp, s w = x := .rfl

@[simp] theorem FormulaCOD.modelsCT_dep (T : CausalTeam sig) (xs : List sig.Dom)
    (y : sig.Dom) :
    (FormulaCOD.dep xs y).ModelsCT T ↔
      ∀ s₁ ∈ T.teamComp, ∀ s₂ ∈ T.teamComp, (∀ w ∈ xs, s₁ w = s₂ w) → s₁ y = s₂ y := .rfl

@[simp] theorem FormulaCOD.modelsCT_and (T : CausalTeam sig) (φ ψ : FormulaCOD sig) :
    (FormulaCOD.and φ ψ).ModelsCT T ↔ φ.ModelsCT T ∧ ψ.ModelsCT T := .rfl

@[simp] theorem FormulaCOD.modelsCT_or (T : CausalTeam sig) (φ ψ : FormulaCOD sig) :
    (FormulaCOD.or φ ψ).ModelsCT T ↔
      ∃ T₁ T₂ : CausalTeam sig, T₁.Subteam T ∧ T₂.Subteam T ∧
        T₁.teamComp ∪ T₂.teamComp = T.teamComp ∧ φ.ModelsCT T₁ ∧ ψ.ModelsCT T₂ := .rfl

@[simp] theorem FormulaCOD.modelsCT_cf (T : CausalTeam sig)
    (ant : List (Σ w : sig.Dom, sig.Ran w)) (φ : FormulaCOD sig) :
    (FormulaCOD.cf ant φ).ModelsCT T ↔
      (IsConsistentAnt ant → φ.ModelsCT (interveneCausalTeam ant T)) := .rfl

@[simp] theorem FormulaCO.modelsGCT_toCOV (T : GenCausalTeam sig) (α : FormulaCO sig) :
    α.toCOV.ModelsGCT T ↔ α.ModelsGCT T := by
  induction α generalizing T with
  | eq | neg => rfl
  | and _ _ ih1 ih2 => simp [ih1, ih2]
  | or _ _ ih1 ih2 => simp [ih1, ih2]
  | cf _ _ ih => simp [ih]

@[simp] theorem FormulaCO.modelsCT_toCOV (T : CausalTeam sig) (α : FormulaCO sig) :
    α.toCOV.ModelsCT T ↔ α.ModelsCT T := by
  induction α generalizing T with
  | eq | neg => rfl
  | and _ _ ih1 ih2 => simp [ih1, ih2]
  | or _ _ ih1 ih2 => simp [ih1, ih2]
  | cf _ _ ih => simp [ih]

@[simp] theorem FormulaCO.modelsGCT_toCOD (T : GenCausalTeam sig) (α : FormulaCO sig) :
    α.toCOD.ModelsGCT T ↔ α.ModelsGCT T := by
  induction α generalizing T with
  | eq | neg => rfl
  | and _ _ ih1 ih2 => simp [ih1, ih2]
  | or _ _ ih1 ih2 => simp [ih1, ih2]
  | cf _ _ ih => simp [ih]

@[simp] theorem FormulaCO.modelsCT_toCOD (T : CausalTeam sig) (α : FormulaCO sig) :
    α.toCOD.ModelsCT T ↔ α.ModelsCT T := by
  induction α generalizing T with
  | eq | neg => rfl
  | and _ _ ih1 ih2 => simp [ih1, ih2]
  | or _ _ ih1 ih2 => simp [ih1, ih2]
  | cf _ _ ih => simp [ih]

@[simp] theorem FormulaCO.modelsCT_neg_ofNonempty (α : FormulaCO sig) (t : Set (Assignment sig))
    (hne : t.Nonempty) (F : CausalEqns sig) (hrec : F.IsRecursive)
    (hcomp : ∀ s ∈ t, F.Compatible s) :
    (FormulaCO.neg α).ModelsCT (CausalTeam.ofNonempty t hne F hrec hcomp) ↔
      ∀ (s : Assignment sig) (hs : s ∈ t),
        ¬ α.ModelsCT (CausalTeam.singleton s F hrec (hcomp s hs)) := .rfl

@[simp] theorem FormulaCOV.modelsCT_neg_ofNonempty (α : FormulaCO sig) (t : Set (Assignment sig))
    (hne : t.Nonempty) (F : CausalEqns sig) (hrec : F.IsRecursive)
    (hcomp : ∀ s ∈ t, F.Compatible s) :
    (FormulaCOV.neg α).ModelsCT (CausalTeam.ofNonempty t hne F hrec hcomp) ↔
      ∀ (s : Assignment sig) (hs : s ∈ t),
        ¬ α.ModelsCT (CausalTeam.singleton s F hrec (hcomp s hs)) := .rfl

@[simp] theorem FormulaCOD.modelsCT_neg_ofNonempty (α : FormulaCO sig) (t : Set (Assignment sig))
    (hne : t.Nonempty) (F : CausalEqns sig) (hrec : F.IsRecursive)
    (hcomp : ∀ s ∈ t, F.Compatible s) :
    (FormulaCOD.neg α).ModelsCT (CausalTeam.ofNonempty t hne F hrec hcomp) ↔
      ∀ (s : Assignment sig) (hs : s ∈ t),
        ¬ α.ModelsCT (CausalTeam.singleton s F hrec (hcomp s hs)) := .rfl

@[simp] theorem FormulaCO.modelsCT_neg_singleton (α : FormulaCO sig) (s : Assignment sig)
    (F : CausalEqns sig) (hrec : F.IsRecursive) (hcomp : F.Compatible s) :
    (FormulaCO.neg α).ModelsCT (CausalTeam.singleton s F hrec hcomp) ↔
      ¬ α.ModelsCT (CausalTeam.singleton s F hrec hcomp) := by
  conv_lhs =>
    rw [show CausalTeam.singleton s F hrec hcomp =
      CausalTeam.ofNonempty {s} (Set.singleton_nonempty s) F hrec fun _ h ↦ h ▸ hcomp from rfl]
  simp only [modelsCT_neg_ofNonempty, Set.mem_singleton_iff]
  exact ⟨fun h ↦ h s rfl, fun h s' hs' ↦ by subst hs'; exact h⟩

theorem FormulaCO.modelsGCT_neg_singleton (α : FormulaCO sig) (st : RecCausalState sig) :
    (FormulaCO.neg α).ModelsGCT {st} ↔ ¬ α.ModelsGCT {st} := by
  simp

@[simp] theorem FormulaCOV.modelsCT_neg_singleton (α : FormulaCO sig) (s : Assignment sig)
    (F : CausalEqns sig) (hrec : F.IsRecursive) (hcomp : F.Compatible s) :
    (FormulaCOV.neg α).ModelsCT (CausalTeam.singleton s F hrec hcomp) ↔
      ¬ α.ModelsCT (CausalTeam.singleton s F hrec hcomp) := by
  conv_lhs =>
    rw [show CausalTeam.singleton s F hrec hcomp =
      CausalTeam.ofNonempty {s} (Set.singleton_nonempty s) F hrec fun _ h ↦ h ▸ hcomp from rfl]
  simp only [modelsCT_neg_ofNonempty, Set.mem_singleton_iff]
  exact ⟨fun h ↦ h s rfl, fun h s' hs' ↦ by subst hs'; exact h⟩

@[simp] theorem FormulaCOD.modelsCT_neg_singleton (α : FormulaCO sig) (s : Assignment sig)
    (F : CausalEqns sig) (hrec : F.IsRecursive) (hcomp : F.Compatible s) :
    (FormulaCOD.neg α).ModelsCT (CausalTeam.singleton s F hrec hcomp) ↔
      ¬ α.ModelsCT (CausalTeam.singleton s F hrec hcomp) := by
  conv_lhs =>
    rw [show CausalTeam.singleton s F hrec hcomp =
      CausalTeam.ofNonempty {s} (Set.singleton_nonempty s) F hrec fun _ h ↦ h ▸ hcomp from rfl]
  simp only [modelsCT_neg_ofNonempty, Set.mem_singleton_iff]
  exact ⟨fun h ↦ h s rfl, fun h s' hs' ↦ by subst hs'; exact h⟩

/-! ### Semantic Entailment and Equivalence -/

/-- Semantic entailment `Δ ⊨^g α` for `FormulaCO`. -/
def FormulaCO.SemEntailsGCT (Δ : Set (FormulaCO sig)) (α : FormulaCO sig) : Prop :=
  ∀ T : GenCausalTeam sig, (∀ δ ∈ Δ, δ.ModelsGCT T) → α.ModelsGCT T

/-- Semantic entailment `Δ ⊨^c α` for `FormulaCO`. -/
def FormulaCO.SemEntailsCT (Δ : Set (FormulaCO sig)) (α : FormulaCO sig) : Prop :=
  ∀ T : CausalTeam sig, (∀ δ ∈ Δ, δ.ModelsCT T) → α.ModelsCT T

/-- Semantic equivalence `α ≡^g β` for `FormulaCO`. -/
def FormulaCO.SemEquivGCT (α β : FormulaCO sig) : Prop :=
  ∀ T : GenCausalTeam sig, α.ModelsGCT T ↔ β.ModelsGCT T

/-- Semantic equivalence `α ≡^c β` for `FormulaCO`. -/
def FormulaCO.SemEquivCT (α β : FormulaCO sig) : Prop :=
  ∀ T : CausalTeam sig, α.ModelsCT T ↔ β.ModelsCT T

/-- Semantic entailment `Γ ⊨^g φ` for `FormulaCOV`. -/
def FormulaCOV.SemEntailsGCT (Γ : Set (FormulaCOV sig)) (φ : FormulaCOV sig) : Prop :=
  ∀ T : GenCausalTeam sig, (∀ γ ∈ Γ, γ.ModelsGCT T) → φ.ModelsGCT T

/-- Semantic entailment `Γ ⊨^c φ` for `FormulaCOV`. -/
def FormulaCOV.SemEntailsCT (Γ : Set (FormulaCOV sig)) (φ : FormulaCOV sig) : Prop :=
  ∀ T : CausalTeam sig, (∀ γ ∈ Γ, γ.ModelsCT T) → φ.ModelsCT T

/-- Semantic equivalence `φ ≡^g ψ` for `FormulaCOV`. -/
def FormulaCOV.SemEquivGCT (φ ψ : FormulaCOV sig) : Prop :=
  ∀ T : GenCausalTeam sig, φ.ModelsGCT T ↔ ψ.ModelsGCT T

/-- Semantic equivalence `φ ≡^c ψ` for `FormulaCOV`. -/
def FormulaCOV.SemEquivCT (φ ψ : FormulaCOV sig) : Prop :=
  ∀ T : CausalTeam sig, φ.ModelsCT T ↔ ψ.ModelsCT T

/-- Semantic entailment `Γ ⊨^g φ` for `FormulaCOD`. -/
def FormulaCOD.SemEntailsGCT (Γ : Set (FormulaCOD sig)) (φ : FormulaCOD sig) : Prop :=
  ∀ T : GenCausalTeam sig, (∀ γ ∈ Γ, γ.ModelsGCT T) → φ.ModelsGCT T

/-- Semantic entailment `Γ ⊨^c φ` for `FormulaCOD`. -/
def FormulaCOD.SemEntailsCT (Γ : Set (FormulaCOD sig)) (φ : FormulaCOD sig) : Prop :=
  ∀ T : CausalTeam sig, (∀ γ ∈ Γ, γ.ModelsCT T) → φ.ModelsCT T

/-- Semantic equivalence `φ ≡^g ψ` for `FormulaCOD`. -/
def FormulaCOD.SemEquivGCT (φ ψ : FormulaCOD sig) : Prop :=
  ∀ T : GenCausalTeam sig, φ.ModelsGCT T ↔ ψ.ModelsGCT T

/-- Semantic equivalence `φ ≡^c ψ` for `FormulaCOD`. -/
def FormulaCOD.SemEquivCT (φ ψ : FormulaCOD sig) : Prop :=
  ∀ T : CausalTeam sig, φ.ModelsCT T ↔ ψ.ModelsCT T

/-! ### Empty Team, Correspondence (`LEMIDENTIFY`), and Closure (`TEOGENDW`) -/

/-- Empty-team property for `FormulaCO` over generalized causal teams. -/
@[simp] theorem FormulaCO.modelsGCT_empty (α : FormulaCO sig) :
    α.ModelsGCT (∅ : GenCausalTeam sig) := by
  induction α with
  | eq | neg => intro st h; simp at h
  | and _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
  | or _ _ ih1 ih2 => exact ⟨∅, ∅, Set.union_empty ∅, ih1, ih2⟩
  | cf _ _ ih => intro _; simpa using ih

/-- Empty-team property for `FormulaCOV` over generalized causal teams. -/
@[simp] theorem FormulaCOV.modelsGCT_empty (φ : FormulaCOV sig) :
    φ.ModelsGCT (∅ : GenCausalTeam sig) := by
  induction φ with
  | eq | neg => intro st h; simp at h
  | and _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
  | or _ _ ih1 ih2 => exact ⟨∅, ∅, Set.union_empty ∅, ih1, ih2⟩
  | vvee _ _ ih1 _ => exact Or.inl ih1
  | cf _ _ ih => intro _; simpa using ih

/-- Empty-team property for `FormulaCOD` over generalized causal teams. -/
@[simp] theorem FormulaCOD.modelsGCT_empty (φ : FormulaCOD sig) :
    φ.ModelsGCT (∅ : GenCausalTeam sig) := by
  induction φ with
  | eq | dep | neg => intro st h; simp at h
  | and _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
  | or _ _ ih1 ih2 => exact ⟨∅, ∅, Set.union_empty ∅, ih1, ih2⟩
  | cf _ _ ih => intro _; simpa using ih

/-- Empty-team property for `FormulaCO` over causal teams. -/
@[simp] theorem FormulaCO.modelsCT_empty (α : FormulaCO sig) :
    α.ModelsCT (.empty : CausalTeam sig) := by
  induction α with
  | eq | neg => intro s h; simp at h
  | and _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
  | or _ _ ih1 ih2 => exact ⟨.empty, .empty, by simp, by simp, by simp, ih1, ih2⟩
  | cf _ _ ih => intro _; simpa using ih

/-- Empty-team property for `FormulaCOV` over causal teams. -/
@[simp] theorem FormulaCOV.modelsCT_empty (φ : FormulaCOV sig) :
    φ.ModelsCT (.empty : CausalTeam sig) := by
  induction φ with
  | eq | neg => intro s h; simp at h
  | and _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
  | or _ _ ih1 ih2 => exact ⟨.empty, .empty, by simp, by simp, by simp, ih1, ih2⟩
  | vvee _ _ ih1 _ => exact Or.inl ih1
  | cf _ _ ih => intro _; simpa using ih

/-- Empty-team property for `FormulaCOD` over causal teams. -/
@[simp] theorem FormulaCOD.modelsCT_empty (φ : FormulaCOD sig) :
    φ.ModelsCT (.empty : CausalTeam sig) := by
  induction φ with
  | eq | dep | neg => intro s h; simp at h
  | and _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
  | or _ _ ih1 ih2 => exact ⟨.empty, .empty, by simp, by simp, by simp, ih1, ih2⟩
  | cf _ _ ih => intro _; simpa using ih

private theorem split_toGen_of_union {T : CausalTeam sig} {T₁ T₂ : CausalTeam sig}
    (h1 : T₁.Subteam T) (h2 : T₂.Subteam T) (hU : T₁.teamComp ∪ T₂.teamComp = T.teamComp) :
    T₁.toGen ∪ T₂.toGen = T.toGen := by
  refine Set.Subset.antisymm
    (Set.union_subset (GenCausalTeam.toGen_subteam_iff.mpr h1)
      (GenCausalTeam.toGen_subteam_iff.mpr h2)) ?_
  intro st hst
  cases T with
  | empty => simp at hst
  | ofNonempty t hne F hrec hcomp =>
    have hassign : st.assign ∈ T₁.teamComp ∪ T₂.teamComp := by
      rw [hU]; exact hst.1
    rcases hassign with hs1 | hs2
    · left
      cases T₁ with
      | empty => simp at hs1
      | ofNonempty t1 _ F1 _ _ => exact ⟨hs1, hst.2.trans h1.2.symm⟩
    · right
      cases T₂ with
      | empty => simp at hs2
      | ofNonempty t2 _ F2 _ _ => exact ⟨hs2, hst.2.trans h2.2.symm⟩

private theorem or_toGen_of_union {T : CausalTeam sig} {S₁ S₂ : GenCausalTeam sig}
    (hU : S₁ ∪ S₂ = T.toGen) :
    ∃ T₁ T₂ : CausalTeam sig, T₁.Subteam T ∧ T₂.Subteam T ∧
      T₁.teamComp ∪ T₂.teamComp = T.teamComp ∧ T₁.toGen = S₁ ∧ T₂.toGen = S₂ := by
  cases T with
  | empty =>
    rw [CausalTeam.toGen_empty, Set.union_empty_iff] at hU
    refine ⟨.empty, .empty, by simp, by simp, by simp, hU.1.symm, hU.2.symm⟩
  | ofNonempty t hne F hrec hcomp =>
    have h1sub : S₁ ⊆ (CausalTeam.ofNonempty t hne F hrec hcomp).toGen :=
      Set.subset_union_left.trans_eq hU
    have h2sub : S₂ ⊆ (CausalTeam.ofNonempty t hne F hrec hcomp).toGen :=
      Set.subset_union_right.trans_eq hU
    have hg1 : (GenCausalTeam.toCausal S₁).toGen = S₁ :=
      GenCausalTeam.toCausal_of_const fun st hst ↦ (h1sub hst).2
    have hg2 : (GenCausalTeam.toCausal S₂).toGen = S₂ :=
      GenCausalTeam.toCausal_of_const fun st hst ↦ (h2sub hst).2
    refine ⟨GenCausalTeam.toCausal S₁, GenCausalTeam.toCausal S₂,
      GenCausalTeam.toGen_subteam_iff.mp (by rw [hg1]; exact h1sub),
      GenCausalTeam.toGen_subteam_iff.mp (by rw [hg2]; exact h2sub), ?_, hg1, hg2⟩
    rw [← GenCausalTeam.teamComp_toGen, ← GenCausalTeam.teamComp_toGen, hg1, hg2,
      ← GenCausalTeam.teamComp_union, hU, GenCausalTeam.teamComp_toGen]

private theorem or_modelsCT_iff_modelsGCT {T : CausalTeam sig}
    {mc₁ mc₂ : CausalTeam sig → Prop} {mg₁ mg₂ : GenCausalTeam sig → Prop}
    (ih1 : ∀ T : CausalTeam sig, mc₁ T ↔ mg₁ T.toGen)
    (ih2 : ∀ T : CausalTeam sig, mc₂ T ↔ mg₂ T.toGen) :
    (∃ T₁ T₂ : CausalTeam sig, T₁.Subteam T ∧ T₂.Subteam T ∧
      T₁.teamComp ∪ T₂.teamComp = T.teamComp ∧ mc₁ T₁ ∧ mc₂ T₂) ↔
    (∃ S₁ S₂ : GenCausalTeam sig, S₁ ∪ S₂ = T.toGen ∧ mg₁ S₁ ∧ mg₂ S₂) := by
  constructor
  · rintro ⟨T₁, T₂, h1, h2, hU, hm1, hm2⟩
    exact ⟨T₁.toGen, T₂.toGen, split_toGen_of_union h1 h2 hU, (ih1 T₁).mp hm1, (ih2 T₂).mp hm2⟩
  · rintro ⟨S₁, S₂, hU, hm1, hm2⟩
    obtain ⟨T₁, T₂, h1, h2, htc, hg1, hg2⟩ := or_toGen_of_union hU
    exact ⟨T₁, T₂, h1, h2, htc, (ih1 T₁).mpr (hg1 ▸ hm1), (ih2 T₂).mpr (hg2 ▸ hm2)⟩

/-- Lemma `LEMIDENTIFY` (i) for `FormulaCO`: `T ⊨^c α ↔ T^g ⊨^g α`. -/
theorem FormulaCO.modelsCT_iff_modelsGCT_toGen (T : CausalTeam sig) (α : FormulaCO sig) :
    α.ModelsCT T ↔ α.ModelsGCT T.toGen := by
  induction α generalizing T with
  | eq w x =>
    cases T with
    | empty => simp [ModelsCT, ModelsGCT]
    | ofNonempty t _ F hrec hcomp =>
      simp only [ModelsCT, CausalTeam.teamComp_ofNonempty, ModelsGCT,
        CausalTeam.mem_toGen_ofNonempty]
      exact ⟨fun h st ⟨hst, _⟩ ↦ h st.assign hst,
        fun h s hs ↦ h ⟨s, F, hrec, hcomp s hs⟩ ⟨hs, rfl⟩⟩
  | neg α ih =>
    cases T with
    | empty => simp [ModelsCT, ModelsGCT]
    | ofNonempty t _ F hrec hcomp =>
      simp only [ModelsCT, CausalTeam.teamComp_ofNonempty, ModelsGCT,
        CausalTeam.mem_toGen_ofNonempty]
      constructor
      · intro h st ⟨hs, heq⟩
        have hsing : ({st} : GenCausalTeam sig) =
            (CausalTeam.singleton st.assign F hrec (hcomp st.assign hs)).toGen := by
          rw [CausalTeam.toGen_singleton]
          ext x
          simp only [Set.mem_singleton_iff, RecCausalState.ext_iff]
          exact ⟨fun hx ↦ ⟨hx.1, hx.2.trans heq⟩, fun ⟨hx1, hx2⟩ ↦ ⟨hx1, hx2.trans heq.symm⟩⟩
        rw [hsing, ← ih]
        exact h st.assign hs
      · intro h s hs
        rw [ih, CausalTeam.toGen_singleton]
        exact h ⟨s, F, hrec, hcomp s hs⟩ ⟨hs, rfl⟩
  | and α β ih1 ih2 => simp [ModelsCT, ModelsGCT, ih1, ih2]
  | or α β ih1 ih2 => exact or_modelsCT_iff_modelsGCT ih1 ih2
  | cf ant α ih =>
    simp only [ModelsCT, ModelsGCT]
    exact forall_congr' fun _ ↦ by rw [ih, toGen_interveneCausalTeam]

/-- Lemma `LEMIDENTIFY` (i) for `FormulaCOV`: `T ⊨^c φ ↔ T^g ⊨^g φ`. -/
theorem FormulaCOV.modelsCT_iff_modelsGCT_toGen (T : CausalTeam sig) (φ : FormulaCOV sig) :
    φ.ModelsCT T ↔ φ.ModelsGCT T.toGen := by
  induction φ generalizing T with
  | eq w x => exact FormulaCO.modelsCT_iff_modelsGCT_toGen T (.eq w x)
  | neg α => exact FormulaCO.modelsCT_iff_modelsGCT_toGen T (.neg α)
  | and _ _ ih1 ih2 => simp [ModelsCT, ModelsGCT, ih1, ih2]
  | or _ _ ih1 ih2 => exact or_modelsCT_iff_modelsGCT ih1 ih2
  | vvee _ _ ih1 ih2 => simp [ModelsCT, ModelsGCT, ih1, ih2]
  | cf ant _ ih =>
    simp only [ModelsCT, ModelsGCT]
    exact forall_congr' fun _ ↦ by rw [ih, toGen_interveneCausalTeam]

/-- Lemma `LEMIDENTIFY` (i) for `FormulaCOD`: `T ⊨^c φ ↔ T^g ⊨^g φ`. -/
theorem FormulaCOD.modelsCT_iff_modelsGCT_toGen (T : CausalTeam sig) (φ : FormulaCOD sig) :
    φ.ModelsCT T ↔ φ.ModelsGCT T.toGen := by
  induction φ generalizing T with
  | eq w x => exact FormulaCO.modelsCT_iff_modelsGCT_toGen T (.eq w x)
  | dep xs y =>
    cases T with
    | empty => simp [ModelsCT, ModelsGCT]
    | ofNonempty t _ F hrec hcomp =>
      simp only [ModelsCT, CausalTeam.teamComp_ofNonempty, ModelsGCT,
        CausalTeam.mem_toGen_ofNonempty]
      constructor
      · intro h st₁ ⟨h1, _⟩ st₂ ⟨h2, _⟩ hag
        exact h st₁.assign h1 st₂.assign h2 hag
      · intro h s₁ hs1 s₂ hs2 hag
        exact h ⟨s₁, F, hrec, hcomp s₁ hs1⟩ ⟨hs1, rfl⟩ ⟨s₂, F, hrec, hcomp s₂ hs2⟩ ⟨hs2, rfl⟩ hag
  | neg α => exact FormulaCO.modelsCT_iff_modelsGCT_toGen T (.neg α)
  | and _ _ ih1 ih2 => simp [ModelsCT, ModelsGCT, ih1, ih2]
  | or _ _ ih1 ih2 => exact or_modelsCT_iff_modelsGCT ih1 ih2
  | cf ant _ ih =>
    simp only [ModelsCT, ModelsGCT]
    exact forall_congr' fun _ ↦ by rw [ih, toGen_interveneCausalTeam]

/-- Lemma `LEMIDENTIFY` (ii): for a generalized causal team `T` with constant function component
`F`, `T ⊨^g φ ↔ T^c ⊨^c φ`. -/
theorem FormulaCO.modelsGCT_iff_modelsCT_toCausal {T : GenCausalTeam sig} {F : CausalEqns sig}
    (hconst : ∀ st ∈ T, st.eqns = F) (α : FormulaCO sig) :
    α.ModelsGCT T ↔ α.ModelsCT (GenCausalTeam.toCausal T) := by
  rw [FormulaCO.modelsCT_iff_modelsGCT_toGen, GenCausalTeam.toCausal_of_const hconst]

/-- Lemma `LEMIDENTIFY` (ii) for `FormulaCOV`. -/
theorem FormulaCOV.modelsGCT_iff_modelsCT_toCausal {T : GenCausalTeam sig} {F : CausalEqns sig}
    (hconst : ∀ st ∈ T, st.eqns = F) (φ : FormulaCOV sig) :
    φ.ModelsGCT T ↔ φ.ModelsCT (GenCausalTeam.toCausal T) := by
  rw [FormulaCOV.modelsCT_iff_modelsGCT_toGen, GenCausalTeam.toCausal_of_const hconst]

/-- Lemma `LEMIDENTIFY` (ii) for `FormulaCOD`. -/
theorem FormulaCOD.modelsGCT_iff_modelsCT_toCausal {T : GenCausalTeam sig} {F : CausalEqns sig}
    (hconst : ∀ st ∈ T, st.eqns = F) (φ : FormulaCOD sig) :
    φ.ModelsGCT T ↔ φ.ModelsCT (GenCausalTeam.toCausal T) := by
  rw [FormulaCOD.modelsCT_iff_modelsGCT_toGen, GenCausalTeam.toCausal_of_const hconst]

private theorem or_modelsGCT_mono {S T : GenCausalTeam sig} (hsub : S ⊆ T)
    {m₁ m₂ : GenCausalTeam sig → Prop}
    (ih1 : ∀ {U V : GenCausalTeam sig}, U ⊆ V → m₁ V → m₁ U)
    (ih2 : ∀ {U V : GenCausalTeam sig}, U ⊆ V → m₂ V → m₂ U)
    (hT : ∃ T₁ T₂ : GenCausalTeam sig, T₁ ∪ T₂ = T ∧ m₁ T₁ ∧ m₂ T₂) :
    ∃ S₁ S₂ : GenCausalTeam sig, S₁ ∪ S₂ = S ∧ m₁ S₁ ∧ m₂ S₂ := by
  obtain ⟨T₁, T₂, hU, h1, h2⟩ := hT
  refine ⟨S ∩ T₁, S ∩ T₂, ?_, ih1 Set.inter_subset_right h1, ih2 Set.inter_subset_right h2⟩
  rw [← Set.inter_union_distrib_left, hU]
  exact Set.inter_eq_self_of_subset_left hsub

/-- Downward closure for `FormulaCO` over generalized causal teams (`TEOGENDW`). -/
theorem FormulaCO.modelsGCT_mono {α : FormulaCO sig} {S T : GenCausalTeam sig} (hsub : S ⊆ T)
    (hT : α.ModelsGCT T) : α.ModelsGCT S := by
  induction α generalizing S T with
  | eq => exact fun st h ↦ hT st (hsub h)
  | neg => exact fun st h ↦ hT st (hsub h)
  | and _ _ ih1 ih2 => exact ⟨ih1 hsub hT.1, ih2 hsub hT.2⟩
  | or _ _ ih1 ih2 => exact or_modelsGCT_mono hsub ih1 ih2 hT
  | cf ant _ ih =>
    intro hcons
    exact ih (interveneGenCausalTeam_mono ant hsub) (hT hcons)

/-- Downward closure for `FormulaCOV` over generalized causal teams (`TEOGENDW`). -/
theorem FormulaCOV.modelsGCT_mono {φ : FormulaCOV sig} {S T : GenCausalTeam sig} (hsub : S ⊆ T)
    (hT : φ.ModelsGCT T) : φ.ModelsGCT S := by
  induction φ generalizing S T with
  | eq => exact fun st h ↦ hT st (hsub h)
  | neg => exact fun st h ↦ hT st (hsub h)
  | and _ _ ih1 ih2 => exact ⟨ih1 hsub hT.1, ih2 hsub hT.2⟩
  | or _ _ ih1 ih2 => exact or_modelsGCT_mono hsub ih1 ih2 hT
  | vvee _ _ ih1 ih2 => exact hT.elim (fun h ↦ Or.inl (ih1 hsub h)) (fun h ↦ Or.inr (ih2 hsub h))
  | cf ant _ ih =>
    intro hcons
    exact ih (interveneGenCausalTeam_mono ant hsub) (hT hcons)

/-- Downward closure for `FormulaCOD` over generalized causal teams (`TEOGENDW`). -/
theorem FormulaCOD.modelsGCT_mono {φ : FormulaCOD sig} {S T : GenCausalTeam sig} (hsub : S ⊆ T)
    (hT : φ.ModelsGCT T) : φ.ModelsGCT S := by
  induction φ generalizing S T with
  | eq => exact fun st h ↦ hT st (hsub h)
  | dep => exact fun st₁ h1 st₂ h2 ↦ hT st₁ (hsub h1) st₂ (hsub h2)
  | neg => exact fun st h ↦ hT st (hsub h)
  | and _ _ ih1 ih2 => exact ⟨ih1 hsub hT.1, ih2 hsub hT.2⟩
  | or _ _ ih1 ih2 => exact or_modelsGCT_mono hsub ih1 ih2 hT
  | cf ant _ ih =>
    intro hcons
    exact ih (interveneGenCausalTeam_mono ant hsub) (hT hcons)

/-- Downward closure for `FormulaCO` over causal teams (`TEOGENDW`). -/
theorem FormulaCO.modelsCT_mono {α : FormulaCO sig} {S T : CausalTeam sig} (hsub : S.Subteam T)
    (hT : α.ModelsCT T) : α.ModelsCT S := by
  rw [FormulaCO.modelsCT_iff_modelsGCT_toGen] at hT ⊢
  exact α.modelsGCT_mono (GenCausalTeam.toGen_subteam_iff.mpr hsub) hT

/-- Downward closure for `FormulaCOV` over causal teams (`TEOGENDW`). -/
theorem FormulaCOV.modelsCT_mono {φ : FormulaCOV sig} {S T : CausalTeam sig} (hsub : S.Subteam T)
    (hT : φ.ModelsCT T) : φ.ModelsCT S := by
  rw [FormulaCOV.modelsCT_iff_modelsGCT_toGen] at hT ⊢
  exact φ.modelsGCT_mono (GenCausalTeam.toGen_subteam_iff.mpr hsub) hT

/-- Downward closure for `FormulaCOD` over causal teams (`TEOGENDW`). -/
theorem FormulaCOD.modelsCT_mono {φ : FormulaCOD sig} {S T : CausalTeam sig} (hsub : S.Subteam T)
    (hT : φ.ModelsCT T) : φ.ModelsCT S := by
  rw [FormulaCOD.modelsCT_iff_modelsGCT_toGen] at hT ⊢
  exact φ.modelsGCT_mono (GenCausalTeam.toGen_subteam_iff.mpr hsub) hT

/-- Union closure for `FormulaCO` over generalized causal teams (`TEOGENDW`). -/
theorem FormulaCO.modelsGCT_union {α : FormulaCO sig} {S T : GenCausalTeam sig}
    (hS : α.ModelsGCT S) (hT : α.ModelsGCT T) : α.ModelsGCT (S ∪ T) := by
  induction α generalizing S T with
  | eq => exact fun st hst ↦ hst.elim (hS st) (hT st)
  | neg => exact fun st hst ↦ hst.elim (hS st) (hT st)
  | and _ _ ih1 ih2 => exact ⟨ih1 hS.1 hT.1, ih2 hS.2 hT.2⟩
  | or _ _ ih1 ih2 =>
    obtain ⟨S₁, S₂, hSU, hS1, hS2⟩ := hS
    obtain ⟨T₁, T₂, hTU, hT1, hT2⟩ := hT
    refine ⟨S₁ ∪ T₁, S₂ ∪ T₂, ?_, ih1 hS1 hT1, ih2 hS2 hT2⟩
    calc
      (S₁ ∪ T₁) ∪ (S₂ ∪ T₂) = (S₁ ∪ S₂) ∪ (T₁ ∪ T₂) := Set.union_union_union_comm S₁ T₁ S₂ T₂
      _ = S ∪ T := by rw [hSU, hTU]
  | cf ant _ ih =>
    intro hcons
    rw [interveneGenCausalTeam_union]
    exact ih (hS hcons) (hT hcons)

/-- Flatness for `FormulaCO` over generalized causal teams (`TEOGENDW`). -/
theorem FormulaCO.modelsGCT_iff_singleton (α : FormulaCO sig) (T : GenCausalTeam sig) :
    α.ModelsGCT T ↔ ∀ st ∈ T, α.ModelsGCT {st} := by
  constructor
  · intro h st hst
    exact α.modelsGCT_mono (Set.singleton_subset_iff.mpr hst) h
  · intro h
    classical
    have hfin : T.Finite := Set.toFinite T
    have hin : ∀ s : Finset (RecCausalState sig),
        (∀ st ∈ (s : Set (RecCausalState sig)), α.ModelsGCT {st}) →
        α.ModelsGCT (s : Set (RecCausalState sig)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert st s _ ih =>
        intro hs
        rw [Finset.coe_insert] at hs ⊢
        rw [← Set.singleton_union]
        exact α.modelsGCT_union (hs st (Set.mem_insert st _))
          (ih fun x hx ↦ hs x (Set.mem_insert_of_mem st hx))
    simpa [hfin.coe_toFinset] using hin hfin.toFinset (by simpa [hfin.coe_toFinset] using h)

/-- Flatness for `FormulaCO` over causal teams (`TEOGENDW`). -/
theorem FormulaCO.modelsCT_iff_singleton (α : FormulaCO sig) (T : CausalTeam sig) :
    α.ModelsCT T ↔
      ∀ (s : Assignment sig) (hs : s ∈ T.teamComp),
        match T with
        | .empty => True
        | .ofNonempty _ _ F hrec hcomp =>
            α.ModelsCT (CausalTeam.singleton s F hrec (hcomp s hs)) := by
  rw [FormulaCO.modelsCT_iff_modelsGCT_toGen, FormulaCO.modelsGCT_iff_singleton]
  cases T with
  | empty => simp
  | ofNonempty t hne F hrec hcomp =>
    simp only [CausalTeam.mem_toGen_ofNonempty, CausalTeam.teamComp_ofNonempty]
    constructor
    · intro h s hs
      rw [FormulaCO.modelsCT_iff_modelsGCT_toGen, CausalTeam.toGen_singleton]
      exact h ⟨s, F, hrec, hcomp s hs⟩ ⟨hs, rfl⟩
    · rintro h ⟨s, G, hGr, hGc⟩ ⟨hs, rfl⟩
      have hsub := h s hs
      rw [FormulaCO.modelsCT_iff_modelsGCT_toGen, CausalTeam.toGen_singleton] at hsub
      exact hsub

/-- Corollary `gct_sem_cons_2_ct`: semantic entailment for `FormulaCO` coincides under `ModelsGCT`
and `ModelsCT`. -/
theorem FormulaCO.semEntailsGCT_iff_semEntailsCT (Δ : Set (FormulaCO sig)) (α : FormulaCO sig) :
    FormulaCO.SemEntailsGCT Δ α ↔ FormulaCO.SemEntailsCT Δ α := by
  constructor
  · intro h T hΔ
    rw [FormulaCO.modelsCT_iff_modelsGCT_toGen]
    exact h T.toGen fun δ hδ ↦ (FormulaCO.modelsCT_iff_modelsGCT_toGen T δ).mp (hΔ δ hδ)
  · intro h T hΔ
    rw [FormulaCO.modelsGCT_iff_singleton]
    intro st hst
    have hsat :
        ∀ δ ∈ Δ, δ.ModelsCT (CausalTeam.singleton st.assign st.eqns st.isRec st.compat) := by
      intro δ hδ
      rw [FormulaCO.modelsCT_iff_modelsGCT_toGen, CausalTeam.toGen_singleton]
      exact δ.modelsGCT_mono (Set.singleton_subset_iff.mpr hst) (hΔ δ hδ)
    have hres := h (CausalTeam.singleton st.assign st.eqns st.isRec st.compat) hsat
    rw [FormulaCO.modelsCT_iff_modelsGCT_toGen, CausalTeam.toGen_singleton] at hres
    exact hres

end Semantics

end Papers.arxiv_2201_08750
