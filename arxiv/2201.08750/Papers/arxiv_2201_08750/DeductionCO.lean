module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fausto Barbero and Fan Yang, "Characterizing counterfactuals and dependencies over causal and
generalized causal teams", arXiv:2201.08750v1 (2022-01-21), https://arxiv.org/abs/2201.08750.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
theorems, and proofs translated and formalized in Lean 4; no endorsement by the original authors or
copyright holders is implied. See README.md. -/

public import Papers.arxiv_2201_08750.CharEqns

/-!
# Natural Deduction System for `CO`, Soundness, and Derivable Rules

Formalizes Section 4.2 of `arXiv:2201.08750v1`: `affects` (`X ⇝ Y`),
`ProvableCO`, structural properties (`mono`, `compact`, `deduction`,
`cut`, `subst`, `botE`), soundness (`soundGCT`, `soundCT`), derivable rules
 (i)–(vii), and completeness helpers.

## Formalization Notes

- In Definition  of `arXiv:2201.08750v1`, `\textsf{Recur}` omits the
  distinctness side condition `X_i ≠ X_j` (`i ≠ j`), without which it is unsound (e.g. `k = 2`
  with `X_1 = X_2` and `|Ran(X_1)| ≥ 2`). Formalized with `xs.Nodup` and `2 ≤ xs.length`.
-/

@[expose] public section

namespace Papers.arxiv_2201_08750

open Relation

universe u v

section DeductionCO
variable {sig : CausalSignature.{u, v}}

/-! ### Composition of Interventions and `cf`-Free Invariance -/

private lemma interveneGenCausalTeam_singleton (ant : List (Σ w : sig.Dom, sig.Ran w))
    (st : RecCausalState sig) : interveneGenCausalTeam ant {st} = {interveneState ant st} := by
  ext x; simp [mem_interveneGenCausalTeam_iff, eq_comm]

private lemma isConsistentAnt_of_subset {ant₁ ant₂ : List (Σ w : sig.Dom, sig.Ran w)}
    (hsub : ∀ p ∈ ant₁, p ∈ ant₂) (h₂ : IsConsistentAnt ant₂) : IsConsistentAnt ant₁ :=
  fun p hp q hq hpq ↦ h₂ p (hsub p hp) q (hsub q hq) hpq

private lemma isConsistentAnt_append_of_disjoint {ant₁ ant₂ : List (Σ w : sig.Dom, sig.Ran w)}
    (hd : Disjoint (antVars ant₁) (antVars ant₂)) (h₁ : IsConsistentAnt ant₁)
    (h₂ : IsConsistentAnt ant₂) : IsConsistentAnt (ant₁ ++ ant₂) := by
  rintro ⟨pw, px⟩ hp ⟨qw, qx⟩ hq hpq; dsimp at hpq; subst hpq
  rcases List.mem_append.mp hp with hp | hp <;> rcases List.mem_append.mp hq with hq | hq
  exacts [h₁ _ hp _ hq rfl, (hd.notMem_of_mem_left ⟨px, hp⟩ ⟨qx, hq⟩).elim,
    (hd.notMem_of_mem_left ⟨qx, hq⟩ ⟨px, hp⟩).elim, h₂ _ hp _ hq rfl]

private lemma isConsistentAnt_antDiff_append {ant₁ ant₂ : List (Σ w : sig.Dom, sig.Ran w)}
    (h₁ : IsConsistentAnt ant₁) (h₂ : IsConsistentAnt ant₂) :
    IsConsistentAnt (antDiff ant₁ ant₂ ++ ant₂) := fun p hp q hq hpq ↦ by
  rcases List.mem_append.mp hp with hp | hp <;> rcases List.mem_append.mp hq with hq | hq
  exacts [h₁ p (mem_antDiff_iff.mp hp).1 q (mem_antDiff_iff.mp hq).1 hpq,
    ((mem_antDiff_iff.mp hp).2 (hpq ▸ List.mem_map_of_mem hq)).elim,
    ((mem_antDiff_iff.mp hq).2 (hpq ▸ List.mem_map_of_mem hp)).elim, h₂ p hp q hq hpq]

private lemma antVars_antDiff_append (ant₁ ant₂ : List (Σ w : sig.Dom, sig.Ran w)) :
    antVars (antDiff ant₁ ant₂ ++ ant₂) = antVars ant₁ ∪ antVars ant₂ := by
  ext w; simp only [antVars_append, Set.mem_union, mem_antVars_iff, mem_antDiff_iff, List.mem_map]
  refine ⟨fun h ↦ h.elim (fun ⟨x, hx, _⟩ ↦ Or.inl ⟨x, hx⟩) Or.inr, fun h ↦ h.elim ?_ Or.inr⟩
  rintro ⟨x, hx⟩; rcases em (∃ p ∈ ant₂, p.1 = w) with ⟨⟨_, y⟩, hy, rfl⟩ | hw
  exacts [Or.inr ⟨y, hy⟩, Or.inl ⟨x, hx, hw⟩]

private theorem interveneAssign_eq_of_reflTransGen {F : CausalEqns sig} (hrec : F.IsRecursive)
    {m₁ m₂ : ∀ w : sig.Dom, Option (sig.Ran w)} (s₀ : Assignment sig) {w : sig.Dom}
    (hm : ∀ u : sig.Dom, ReflTransGen F.causalDigraph.Adj u w → m₁ u = m₂ u) :
    interveneAssign F hrec m₁ s₀ w = interveneAssign F hrec m₂ s₀ w := by
  classical
  refine (wellFounded_transGen_of_isRecursive hrec).induction (C := fun w ↦
    (∀ u, ReflTransGen F.causalDigraph.Adj u w → m₁ u = m₂ u) →
    interveneAssign F hrec m₁ s₀ w = interveneAssign F hrec m₂ s₀ w) w (fun w ih hmw ↦ ?_) hm
  rw [interveneAssign_eq F hrec, interveneAssign_eq F hrec, hmw w .refl]
  cases m₂ w; swap; · rfl
  by_cases hw : w ∈ F.endo <;> simp only [hw, ↓reduceIte]
  exact F.fn_dep w _ _ fun p hp ↦ ih p (.single hp) fun u hu ↦ hmw u (hu.tail hp)

/-- Composition of two consistent sequential interventions `ant₁` then `ant₂` equals
`antDiff ant₁ ant₂ ++ ant₂`. -/
theorem interveneState_interveneState_of_consistent
    {ant₁ ant₂ : List (Σ w : sig.Dom, sig.Ran w)}
    (h₁ : IsConsistentAnt ant₁) (h₂ : IsConsistentAnt ant₂) (st : RecCausalState sig) :
    interveneState ant₂ (interveneState ant₁ st) =
      interveneState (antDiff ant₁ ant₂ ++ ant₂) st := by
  classical
  have h₁₂ := isConsistentAnt_antDiff_append h₁ h₂
  refine RecCausalState.ext (funext fun w ↦ ?_) (by simp only [interveneState_eqns,
    interveneEqns_def, CausalEqns.restrictEndo_restrictEndo, antVars_antDiff_append])
  refine (wellFounded_transGen_of_isRecursive st.isRec).induction (C := fun w ↦
    (interveneState ant₂ (interveneState ant₁ st)).assign w =
      (interveneState (antDiff ant₁ ant₂ ++ ant₂) st).assign w) w fun w ih ↦ ?_
  simp only [interveneState_assign, interveneState_eqns]
  rw [interveneAssign_eq (interveneEqns st.eqns ant₁),
    interveneAssign_eq st.eqns st.isRec (antToMap (antDiff ant₁ ant₂ ++ ant₂))]
  by_cases hw₂ : w ∈ antVars ant₂
  · obtain ⟨x, hx⟩ := mem_antVars_iff.mp hw₂
    rw [(antToMap_eq_some_iff h₂ w x).mpr hx,
      (antToMap_eq_some_iff h₁₂ w x).mpr (List.mem_append_right _ hx)]
  · rw [(antToMap_eq_none_iff_not_mem_antVars ant₂ w).mpr hw₂]; dsimp only
    by_cases hw₁ : w ∈ antVars ant₁
    · obtain ⟨x, hx⟩ := mem_antVars_iff.mp hw₁
      rw [(antToMap_eq_some_iff h₁₂ w x).mpr (List.mem_append_left _ (mem_antDiff_iff.mpr
        ⟨hx, fun h ↦ let ⟨⟨_, y⟩, hy, rfl⟩ := List.mem_map.mp h; hw₂ ⟨y, hy⟩⟩)),
        interveneAssign_eq st.eqns st.isRec, (antToMap_eq_some_iff h₁ w x).mpr hx]
      simp [interveneEqns_endo, hw₁]
    · rw [(antToMap_eq_none_iff_not_mem_antVars _ w).mpr
        (antVars_antDiff_append ant₁ ant₂ ▸ fun h ↦ h.elim hw₁ hw₂)]; dsimp only
      by_cases hwe : w ∈ st.eqns.endo
      · simp only [interveneEqns_endo, Set.mem_sdiff, hwe, hw₁, not_false_eq_true, and_self,
          ↓reduceIte, interveneEqns_fn_of_mem ⟨hwe, hw₁⟩]
        exact st.eqns.fn_dep w _ _ fun p hp ↦ by
          simpa [interveneState_assign] using ih p (.single hp)
      · simp only [interveneEqns_endo, Set.mem_sdiff, hwe, false_and, ↓reduceIte,
          interveneAssign_eq st.eqns st.isRec,
          (antToMap_eq_none_iff_not_mem_antVars ant₁ w).mpr hw₁]

/-- Composition of two disjoint consistent sequential interventions equals `ant₁ ++ ant₂`. -/
theorem interveneState_interveneState_of_disjoint
    {ant₁ ant₂ : List (Σ w : sig.Dom, sig.Ran w)}
    (hdisj : Disjoint (antVars ant₁) (antVars ant₂)) (h₁ : IsConsistentAnt ant₁)
    (h₂ : IsConsistentAnt ant₂) (st : RecCausalState sig) :
    interveneState ant₂ (interveneState ant₁ st) = interveneState (ant₁ ++ ant₂) st := by
  have hmem p : p ∈ antDiff ant₁ ant₂ ++ ant₂ ↔ p ∈ ant₁ ++ ant₂ := by
    rcases p with ⟨pw, px⟩; simp only [List.mem_append, mem_antDiff_iff, List.mem_map]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl h1.1) Or.inr, fun h ↦ h.elim (fun h1 ↦ Or.inl ⟨h1,
      fun ⟨⟨_, y⟩, hy, rfl⟩ ↦ hdisj.notMem_of_mem_left ⟨px, h1⟩ ⟨y, hy⟩⟩) Or.inr⟩
  rw [interveneState_interveneState_of_consistent h₁ h₂ st]
  refine RecCausalState.ext (funext fun w ↦ ?_) (by rw [interveneState_eqns, interveneState_eqns,
    interveneEqns_def, interveneEqns_def, antVars_antDiff_append, antVars_append])
  simp only [interveneState_assign]
  refine interveneAssign_eq_of_reflTransGen st.isRec st.assign fun u _ ↦ ?_
  cases hmap : antToMap (ant₁ ++ ant₂) u
  · rw [antToMap_eq_none_iff] at hmap ⊢; exact fun p hp ↦ hmap p ((hmem p).mp hp)
  · exact (antToMap_eq_some_iff (isConsistentAnt_antDiff_append h₁ h₂) u _).mpr ((hmem ⟨u, _⟩).mpr
      ((antToMap_eq_some_iff (isConsistentAnt_append_of_disjoint hdisj h₁ h₂) u _).mp hmap))

private lemma interveneGenCausalTeam_comp {ant₁ ant₂ ant : List (Σ w : sig.Dom, sig.Ran w)}
    (h : ∀ st, interveneState ant₂ (interveneState ant₁ st) = interveneState ant st)
    (T : GenCausalTeam sig) :
    interveneGenCausalTeam ant₂ (interveneGenCausalTeam ant₁ T) = interveneGenCausalTeam ant T := by
  ext st; simp only [mem_interveneGenCausalTeam_iff]
  exact ⟨fun ⟨_, ⟨s, hs, rfl⟩, h0⟩ ↦ ⟨s, hs, (h s).symm.trans h0⟩,
    fun ⟨s, hs, h0⟩ ↦ ⟨_, ⟨s, hs, rfl⟩, (h s).trans h0⟩⟩

private theorem modelsGCT_mp_of_teamComp_eq_of_isCfFree {α : FormulaCO sig} (hcf : α.IsCfFree)
    {S T : GenCausalTeam sig} (htc : S.teamComp = T.teamComp)
    (hS : α.ModelsGCT S) : α.ModelsGCT T := by
  induction α generalizing S T with
  | eq w x =>
    intro st hst; obtain ⟨s₀, hs₀, ha⟩ := GenCausalTeam.mem_teamComp_iff.mp
      (htc ▸ GenCausalTeam.mem_teamComp_iff.mpr ⟨st, hst, rfl⟩); exact ha ▸ hS s₀ hs₀
  | neg β ih =>
    intro st hst hβ; obtain ⟨s₀, hs₀, ha⟩ := GenCausalTeam.mem_teamComp_iff.mp
      (htc ▸ GenCausalTeam.mem_teamComp_iff.mpr ⟨st, hst, rfl⟩)
    exact hS s₀ hs₀ (ih hcf (by simp [ha]) hβ)
  | and _ _ ih1 ih2 => exact ⟨ih1 hcf.1 htc hS.1, ih2 hcf.2 htc hS.2⟩
  | or β₁ β₂ ih1 ih2 =>
    obtain ⟨S₁, S₂, hU, h1, h2⟩ := hS
    have hsub {W : GenCausalTeam sig} (hWS : W ⊆ S) :
        W.teamComp = GenCausalTeam.teamComp {st ∈ T | st.assign ∈ W.teamComp} := by
      ext s; simp only [GenCausalTeam.mem_teamComp_iff, Set.mem_sep_iff]
      refine ⟨fun ⟨st, hst, hs⟩ ↦ ?_, fun ⟨_, ⟨_, s₀, hs₀, ha⟩, hs⟩ ↦ ⟨s₀, hs₀, ha.trans hs⟩⟩
      obtain ⟨st', hst', ha'⟩ := GenCausalTeam.mem_teamComp_iff.mp
        (htc ▸ GenCausalTeam.mem_teamComp_iff.mpr ⟨st, hWS hst, hs⟩)
      exact ⟨st', ⟨hst', st, hst, hs ▸ ha'.symm⟩, ha'⟩
    refine ⟨_, _, ?_, ih1 hcf.1 (hsub (hU ▸ Set.subset_union_left)) h1,
      ih2 hcf.2 (hsub (hU ▸ Set.subset_union_right)) h2⟩
    ext st; simp only [Set.mem_union, Set.mem_sep_iff]
    exact ⟨fun h ↦ h.elim And.left And.left, fun hst ↦ (GenCausalTeam.teamComp_union S₁ S₂ ▸ hU ▸
      htc ▸ GenCausalTeam.mem_teamComp_iff.mpr ⟨st, hst, rfl⟩).imp (⟨hst, ·⟩) (⟨hst, ·⟩)⟩
  | cf => exact False.elim hcf

/-! ### The `affects` Formula (`X ⇝ Y`) and Causal Reachability -/

/-- List of all disjuncts forming the "causally affects" formula `X ⇝ Y`. -/
noncomputable def affectsDisjuncts (sig : CausalSignature.{u, v}) (X Y : sig.Dom) :
    List (FormulaCO sig) := by
  classical
  exact ((Finset.univ.erase X).erase Y).powerset.toList.flatMap fun Z ↦
    (allAssignmentsList sig).flatMap fun s ↦ (Finset.univ : Finset (sig.Ran X)).toList.flatMap
      fun x ↦ ((Finset.univ : Finset (sig.Ran X)).erase x).toList.flatMap fun x' ↦
        (Finset.univ : Finset (sig.Ran Y)).toList.flatMap fun y ↦
          ((Finset.univ : Finset (sig.Ran Y)).erase y).toList.map fun y' ↦
            .cf (antOfFinset Z s) (.and (.cf [⟨X, x⟩] (.eq Y y)) (.cf [⟨X, x'⟩] (.eq Y y')))

private theorem mem_affectsDisjuncts_iff {X Y : sig.Dom} {φ : FormulaCO sig} :
    φ ∈ affectsDisjuncts sig X Y ↔
      ∃ (Z : Finset sig.Dom) (s : Assignment sig) (x x' : sig.Ran X) (y y' : sig.Ran Y),
        X ∉ Z ∧ Y ∉ Z ∧ x ≠ x' ∧ y ≠ y' ∧ φ = .cf (antOfFinset Z s)
          (.and (.cf [⟨X, x⟩] (.eq Y y)) (.cf [⟨X, x'⟩] (.eq Y y'))) := by
  classical
  simp only [affectsDisjuncts, List.mem_flatMap, List.mem_map, Finset.mem_toList,
    Finset.mem_powerset, Finset.subset_iff, Finset.mem_erase, Finset.mem_univ, and_true,
    mem_allAssignmentsList, true_and]
  exact ⟨fun ⟨Z, hZ, s, x, x', hx, y, y', hy, h⟩ ↦ ⟨Z, s, x, x', y, y', fun c ↦ (hZ c).2 rfl,
      fun c ↦ (hZ c).1 rfl, hx.symm, hy.symm, h.symm⟩, fun ⟨Z, s, x, x', y, y', hX, hY, hx,
      hy, h⟩ ↦ ⟨Z, fun _ hw ↦ ⟨fun c ↦ hY (c ▸ hw), fun c ↦ hX (c ▸ hw)⟩, s, x, x', hx.symm, y,
      y', hy.symm, h.symm⟩⟩

/-- The `CO`-formula `X ⇝ Y` ("`X` causally affects `Y`"). -/
noncomputable def affects (sig : CausalSignature.{u, v}) (X Y : sig.Dom) : FormulaCO sig :=
  FormulaCO.bigOr sig (affectsDisjuncts sig X Y)

lemma affects_def (sig : CausalSignature.{u, v}) (X Y : sig.Dom) :
    affects sig X Y = FormulaCO.bigOr sig (affectsDisjuncts sig X Y) := rfl

theorem FormulaCO.modelsGCT_singleton_bigOr (st : RecCausalState sig) (l : List (FormulaCO sig)) :
    (FormulaCO.bigOr sig l).ModelsGCT {st} ↔ ∃ φ ∈ l, φ.ModelsGCT {st} := by
  rw [FormulaCO.modelsGCT_bigOr_iff]
  refine ⟨fun ⟨S, hU, hm⟩ ↦ ?_, fun ⟨φ, hmem, hφ⟩ ↦ ?_⟩
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hU.symm ▸ Set.mem_singleton st)
    exact ⟨l[i], List.getElem_mem i.isLt, (l[i]).modelsGCT_mono (by simpa) (hm i)⟩
  · classical
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
    refine ⟨fun j ↦ if j = ⟨i, hi⟩ then {st} else ∅, by ext x; simp [eq_comm], fun j ↦ ?_⟩
    dsimp only; split_ifs with hji; exacts [hji ▸ hφ, (l[j.1]).modelsGCT_empty]

/-- Characterization of singleton satisfaction `(affects sig X Y).ModelsGCT {st}`. -/
theorem modelsGCT_singleton_affects {X Y : sig.Dom} {st : RecCausalState sig} :
    (affects sig X Y).ModelsGCT {st} ↔
      ∃ (Z : Finset sig.Dom) (s : Assignment sig) (x x' : sig.Ran X) (y y' : sig.Ran Y),
        X ∉ Z ∧ Y ∉ Z ∧ x ≠ x' ∧ y ≠ y' ∧
        (interveneState [⟨X, x⟩] (interveneState (antOfFinset Z s) st)).assign Y = y ∧
        (interveneState [⟨X, x'⟩] (interveneState (antOfFinset Z s) st)).assign Y = y' := by
  simp [affects_def, FormulaCO.modelsGCT_singleton_bigOr, mem_affectsDisjuncts_iff,
    interveneGenCausalTeam_singleton, isConsistentAnt_antOfFinset]

/-- If `X ≠ Y` and `X ⇝ Y` holds at `st`, then `X` reaches `Y` in `st.eqns.causalDigraph`. -/
theorem transGen_adj_of_modelsGCT_affects {X Y : sig.Dom} {st : RecCausalState sig}
    (hne : X ≠ Y) (haff : (affects sig X Y).ModelsGCT {st}) :
    Relation.TransGen st.eqns.causalDigraph.Adj X Y := by
  obtain ⟨Z, s, x, x', y, y', -, -, -, hyy', h1, h2⟩ := modelsGCT_singleton_affects.mp haff
  let st₀ := interveneState (antOfFinset Z s) st
  have ⟨u, huY, hmapne⟩ : ∃ u, ReflTransGen st₀.eqns.causalDigraph.Adj u Y ∧
      antToMap [⟨X, x⟩] u ≠ antToMap [⟨X, x'⟩] u := by
    by_contra hnot; push Not at hnot
    exact hyy' (h1 ▸ h2 ▸ interveneAssign_eq_of_reflTransGen st₀.isRec st₀.assign hnot)
  have huX : u = X := by_contra fun huX ↦ by
    have hnone x₀ : antToMap [⟨X, x₀⟩] u = none := (antToMap_eq_none_iff _ u).mpr
      fun p hp heq ↦ huX (List.mem_singleton.mp hp ▸ heq).symm
    exact hmapne ((hnone x).trans (hnone x').symm)
  subst huX
  classical
  refine TransGen.mono (fun a b hab ↦ ?_) _ _
    ((reflTransGen_iff_eq_or_transGen.mp huY).resolve_left hne.symm)
  rw [CausalEqns.causalDigraph_adj] at hab ⊢; rw [interveneState_eqns, interveneEqns_def] at hab
  by_cases hb : b ∈ st.eqns.endo \ antVars (antOfFinset Z s)
  · rwa [CausalEqns.restrictEndo_pa_of_mem hb] at hab
  · rw [(st.eqns.restrictEndo (antVars (antOfFinset Z s))).pa_exo b hb] at hab; exact hab.elim

/-! ### The `CO` Natural Deduction System (`co-system-df`) -/

/-- The natural deduction system `Γ ⊢ α` for `CO` (`co-system-df`), with `xs.Nodup` and
`2 ≤ xs.length` made explicit in `recur` to ensure soundness. -/
inductive ProvableCO : Set (FormulaCO sig) → FormulaCO sig → Prop where
  | ax {Γ} {φ : FormulaCO sig} (h : φ ∈ Γ) : ProvableCO Γ φ
  | valDef (Γ : Set (FormulaCO sig)) (w : sig.Dom) : ProvableCO Γ
      (FormulaCO.bigOr sig ((Finset.univ : Finset (sig.Ran w)).toList.map fun x ↦ .eq w x))
  | valUnq {Γ} {w : sig.Dom} {x x' : sig.Ran w} (hne : x ≠ x') :
      ProvableCO Γ (.eq w x) → ProvableCO Γ (.neq w x')
  | andI {Γ} {φ ψ : FormulaCO sig} : ProvableCO Γ φ → ProvableCO Γ ψ → ProvableCO Γ (.and φ ψ)
  | andEL {Γ} {φ ψ : FormulaCO sig} : ProvableCO Γ (.and φ ψ) → ProvableCO Γ φ
  | andER {Γ} {φ ψ : FormulaCO sig} : ProvableCO Γ (.and φ ψ) → ProvableCO Γ ψ
  | orIL {Γ} {φ ψ : FormulaCO sig} : ProvableCO Γ φ → ProvableCO Γ (.or φ ψ)
  | orIR {Γ} {φ ψ : FormulaCO sig} : ProvableCO Γ ψ → ProvableCO Γ (.or φ ψ)
  | orE {Γ} {φ ψ α : FormulaCO sig} : ProvableCO Γ (.or φ ψ) →
      ProvableCO (insert φ Γ) α → ProvableCO (insert ψ Γ) α → ProvableCO Γ α
  | negI {Γ α} : ProvableCO (insert α Γ) (FormulaCO.bot sig) → ProvableCO Γ (.neg α)
  | negE {Γ} {α φ : FormulaCO sig} : ProvableCO Γ α → ProvableCO Γ (.neg α) → ProvableCO Γ φ
  | raa {Γ α} : ProvableCO (insert (.neg α) Γ) (FormulaCO.bot sig) → ProvableCO Γ α
  | cfEff {Γ} {ant : List (Σ w : sig.Dom, sig.Ran w)} {w : sig.Dom} {y : sig.Ran w}
      (hmem : ⟨w, y⟩ ∈ ant) : ProvableCO Γ (.cf ant (.eq w y))
  | cfI {Γ ant} {θ : FormulaCO sig} (hcf : θ.IsCfFree) :
      ProvableCO Γ (FormulaCO.eqSeq sig ant) → ProvableCO Γ θ → ProvableCO Γ (.cf ant θ)
  | exFalsoCf {Γ} {ant : List (Σ w : sig.Dom, sig.Ran w)} (φ : FormulaCO sig)
      (hinc : ¬ IsConsistentAnt ant) : ProvableCO Γ (.cf ant φ)
  | cfBotE {Γ} {ant : List (Σ w : sig.Dom, sig.Ran w)} {φ : FormulaCO sig}
      (hcons : IsConsistentAnt ant) : ProvableCO Γ (.cf ant (FormulaCO.bot sig)) → ProvableCO Γ φ
  | cfRplA {Γ ant₁ ant₂ φ} : ProvableCO Γ (.cf ant₁ φ) →
      ProvableCO {FormulaCO.eqSeq sig ant₁} (FormulaCO.eqSeq sig ant₂) →
      ProvableCO {FormulaCO.eqSeq sig ant₂} (FormulaCO.eqSeq sig ant₁) → ProvableCO Γ (.cf ant₂ φ)
  | cfRplC {Γ ant φ ψ} : ProvableCO Γ (.cf ant φ) → ProvableCO {φ} ψ → ProvableCO Γ (.cf ant ψ)
  | cfAndI {Γ ant φ ψ} :
      ProvableCO Γ (.cf ant φ) → ProvableCO Γ (.cf ant ψ) → ProvableCO Γ (.cf ant (.and φ ψ))
  | negCfE {Γ ant α} : ProvableCO Γ (.neg (.cf ant α)) → ProvableCO Γ (.cf ant (.neg α))
  | cfExtr {Γ} {ant₁ : List (Σ w : sig.Dom, sig.Ran w)} {ant₂ φ} (hcons : IsConsistentAnt ant₁) :
      ProvableCO Γ (.cf ant₁ (.cf ant₂ φ)) → ProvableCO Γ (.cf (antDiff ant₁ ant₂ ++ ant₂) φ)
  | cfExp {Γ} {ant₁ ant₂ : List (Σ w : sig.Dom, sig.Ran w)} {φ : FormulaCO sig}
      (hdisj : Disjoint (antVars ant₁) (antVars ant₂)) :
      ProvableCO Γ (.cf (ant₁ ++ ant₂) φ) → ProvableCO Γ (.cf ant₁ (.cf ant₂ φ))
  | recur {Γ} (xs : List sig.Dom) (hnd : xs.Nodup) (hlen : 2 ≤ xs.length) :
      (∀ (i : ℕ) (hi : i + 1 < xs.length), ProvableCO Γ (affects sig xs[i] xs[i + 1])) →
      ProvableCO Γ (.neg (affects sig (xs[xs.length - 1]'(by omega)) (xs[0]'(by omega))))

/-! ### Structural Properties and Basic Propositional Helpers -/

theorem ProvableCO.mono {Γ Δ : Set (FormulaCO sig)} {φ : FormulaCO sig}
    (hsub : Γ ⊆ Δ) (h : ProvableCO Γ φ) : ProvableCO Δ φ := by
  induction h generalizing Δ with
  | ax hm => exact ax (hsub hm)
  | orE _ _ _ i0 i1 i2 =>
    exact orE (i0 hsub) (i1 (Set.insert_subset_insert hsub)) (i2 (Set.insert_subset_insert hsub))
  | negI _ ih => exact negI (ih (Set.insert_subset_insert hsub))
  | raa _ ih => exact raa (ih (Set.insert_subset_insert hsub))
  | cfRplA _ h12 h21 ih => exact cfRplA (ih hsub) h12 h21
  | cfRplC _ hc ih => exact cfRplC (ih hsub) hc
  | recur xs hnd hlen _ ih => exact recur xs hnd hlen fun i hi ↦ ih i hi hsub
  | _ =>
    first
    | exact valDef _ _ | exact cfEff ‹_› | exact exFalsoCf _ ‹_›
    | ( rename_i ih
        first
        | exact valUnq ‹_› (ih hsub) | exact andEL (ih hsub) | exact andER (ih hsub)
        | exact orIL (ih hsub) | exact orIR (ih hsub) | exact cfBotE ‹_› (ih hsub)
        | exact negCfE (ih hsub) | exact cfExtr ‹_› (ih hsub) | exact cfExp ‹_› (ih hsub) )
    | ( rename_i i1 i2
        first
        | exact andI (i1 hsub) (i2 hsub) | exact negE (i1 hsub) (i2 hsub)
        | exact cfI ‹_› (i1 hsub) (i2 hsub) | exact cfAndI (i1 hsub) (i2 hsub) )

theorem ProvableCO.botE {Γ : Set (FormulaCO sig)} {φ : FormulaCO sig}
    (h : ProvableCO Γ (FormulaCO.bot sig)) : ProvableCO Γ φ :=
  let h' := FormulaCO.bot_def sig ▸ h; negE (andEL h') (andER h')

theorem ProvableCO.top (Γ : Set (FormulaCO sig)) : ProvableCO Γ (FormulaCO.top sig) :=
  (FormulaCO.top_def sig).symm ▸ negI (ax (Set.mem_insert _ _))

/-- Derivable rule (i): weak modus ponens (`α, ¬α ∨ β ⊢ β`). -/
theorem ProvableCO.weakMP {Γ : Set (FormulaCO sig)} {α β : FormulaCO sig}
    (hα : ProvableCO Γ α) (himp : ProvableCO Γ (.or (.neg α) β)) : ProvableCO Γ β :=
  orE himp (negE (hα.mono (Set.subset_insert _ _)) (ax (Set.mem_insert _ _)))
    (ax (Set.mem_insert _ _))

theorem ProvableCO.deduction {Γ : Set (FormulaCO sig)} {α β : FormulaCO sig}
    (h : ProvableCO (insert α Γ) β) : ProvableCO Γ (.or (.neg α) β) :=
  raa (negE (orIL (negI (negE (orIR (h.mono (Set.insert_subset_insert (Set.subset_insert _ _))))
    (ax (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))))) (ax (Set.mem_insert _ _)))

theorem ProvableCO.cut {Γ : Set (FormulaCO sig)} {α β : FormulaCO sig}
    (hα : ProvableCO Γ α) (hβ : ProvableCO (insert α Γ) β) : ProvableCO Γ β :=
  weakMP hα hβ.deduction

private lemma compact_union {Γ : Set (FormulaCO sig)} {φ₁ φ₂ ψ : FormulaCO sig}
    (i1 : ∃ s : Finset (FormulaCO sig), (s : Set _) ⊆ Γ ∧ ProvableCO (s : Set _) φ₁)
    (i2 : ∃ s : Finset (FormulaCO sig), (s : Set _) ⊆ Γ ∧ ProvableCO (s : Set _) φ₂)
    (f : ∀ {Δ : Set (FormulaCO sig)}, ProvableCO Δ φ₁ → ProvableCO Δ φ₂ → ProvableCO Δ ψ) :
    ∃ s : Finset (FormulaCO sig), (s : Set _) ⊆ Γ ∧ ProvableCO (s : Set _) ψ := by
  classical
  obtain ⟨s₁, h1, p1⟩ := i1; obtain ⟨s₂, h2, p2⟩ := i2
  exact ⟨s₁ ∪ s₂, by simp [h1, h2], f (p1.mono (Finset.coe_subset.mpr Finset.subset_union_left))
    (p2.mono (Finset.coe_subset.mpr Finset.subset_union_right))⟩

private lemma compact_erase {Γ : Set (FormulaCO sig)} {α φ : FormulaCO sig}
    (ih : ∃ s : Finset (FormulaCO sig), (s : Set _) ⊆ insert α Γ ∧ ProvableCO (s : Set _) φ) :
    ∃ s : Finset (FormulaCO sig), (s : Set _) ⊆ Γ ∧ ProvableCO (insert α (s : Set _)) φ := by
  classical
  obtain ⟨s, hs, hp⟩ := ih
  exact ⟨s.erase α, fun _ hx ↦ let hm := Finset.mem_erase.mp (Finset.mem_coe.mp hx)
      (Set.mem_insert_iff.mp (hs hm.2)).resolve_left hm.1,
    hp.mono fun x hx ↦ if h : x = α then h ▸ Set.mem_insert _ _
      else Set.mem_insert_of_mem _ (Finset.mem_erase.mpr ⟨h, hx⟩)⟩

/-- Compactness of `ProvableCO`: every derivation uses only finitely many premises. -/
theorem ProvableCO.compact {Γ : Set (FormulaCO sig)} {φ : FormulaCO sig} (h : ProvableCO Γ φ) :
    ∃ s : Finset (FormulaCO sig), (s : Set (FormulaCO sig)) ⊆ Γ ∧ ProvableCO (s : Set _) φ := by
  classical
  induction h with
  | @ax Γ φ hm => exact ⟨{φ}, by simpa using hm, ax (by simp)⟩
  | orE _ _ _ i0 i1 i2 =>
    obtain ⟨s₀, h0, p0⟩ := i0; obtain ⟨s₁, h1, p1⟩ := compact_erase i1
    obtain ⟨s₂, h2, p2⟩ := compact_erase i2
    exact ⟨s₀ ∪ (s₁ ∪ s₂), by simp [h0, h1, h2], orE (p0.mono fun _ h ↦ by simp [h])
      (p1.mono (Set.insert_subset_insert fun _ h ↦ by simp [h]))
      (p2.mono (Set.insert_subset_insert fun _ h ↦ by simp [h]))⟩
  | negI _ ih => exact (compact_erase ih).imp fun _ ⟨hs, hp⟩ ↦ ⟨hs, negI hp⟩
  | raa _ ih => exact (compact_erase ih).imp fun _ ⟨hs, hp⟩ ↦ ⟨hs, raa hp⟩
  | cfRplA _ h12 h21 ih => exact ih.imp fun _ ⟨hs, hp⟩ ↦ ⟨hs, cfRplA hp h12 h21⟩
  | cfRplC _ hc ih => exact ih.imp fun _ ⟨hs, hp⟩ ↦ ⟨hs, cfRplC hp hc⟩
  | recur xs hnd hlen _ ih =>
    choose f hf hp using fun i : Fin (xs.length - 1) ↦ ih i.1 (by omega)
    exact ⟨Finset.univ.biUnion f, fun _ hx ↦ match Finset.mem_biUnion.mp
        (Finset.mem_coe.mp hx) with | ⟨i, _, hi⟩ => hf i hi,
      recur xs hnd hlen fun i hi ↦ (hp ⟨i, by omega⟩).mono
        (Finset.coe_subset.mpr (Finset.subset_biUnion_of_mem f (Finset.mem_univ _)))⟩
  | _ =>
    first
    | exact ⟨∅, by simp, valDef _ _⟩ | exact ⟨∅, by simp, cfEff ‹_›⟩
    | exact ⟨∅, by simp, exFalsoCf _ ‹_›⟩
    | ( rename_i ih; refine ih.imp fun _ ⟨hs, hp⟩ ↦ ⟨hs, ?_⟩
        first
        | exact valUnq ‹_› hp | exact andEL hp | exact andER hp | exact orIL hp | exact orIR hp
        | exact cfBotE ‹_› hp | exact negCfE hp | exact cfExtr ‹_› hp | exact cfExp ‹_› hp )
    | ( rename_i i1 i2
        first
        | exact compact_union i1 i2 andI | exact compact_union i1 i2 negE
        | exact compact_union i1 i2 (cfI ‹_›) | exact compact_union i1 i2 cfAndI )

/-- Simultaneous premise substitution / generalized cut in `ProvableCO`. -/
theorem ProvableCO.subst {Γ Δ : Set (FormulaCO sig)} {φ : FormulaCO sig}
    (h : ProvableCO Γ φ) (hsub : ∀ γ ∈ Γ, ProvableCO Δ γ) : ProvableCO Δ φ := by
  classical
  obtain ⟨s, hsSub, hsProv⟩ := h.compact
  have hsΔ : ∀ γ ∈ (s : Set _), ProvableCO Δ γ := fun γ hγ ↦ hsub γ (hsSub hγ)
  clear h hsub hsSub; induction s using Finset.induction_on generalizing φ with
  | empty => exact hsProv.mono (by simp)
  | @insert α _ _ ih =>
    rw [Finset.coe_insert] at hsProv hsΔ
    exact weakMP (hsΔ α (Set.mem_insert _ _))
      (ih (deduction hsProv) fun x hx ↦ hsΔ x (Set.mem_insert_of_mem _ hx))

/-! ### Soundness over Generalized and Standard Causal Teams -/

private theorem interveneState_equiv_of_semEntailsGCT
    {ant₁ ant₂ : List (Σ w : sig.Dom, sig.Ran w)}
    (h12 : FormulaCO.SemEntailsGCT {FormulaCO.eqSeq sig ant₁} (FormulaCO.eqSeq sig ant₂))
    (h21 : FormulaCO.SemEntailsGCT {FormulaCO.eqSeq sig ant₂} (FormulaCO.eqSeq sig ant₁))
    (hcons₂ : IsConsistentAnt ant₂) : IsConsistentAnt ant₁ ∧
      ∀ st : RecCausalState sig, (interveneState ant₁ st).Equiv (interveneState ant₂ st) := by
  classical
  let s₂ : Assignment sig := fun w ↦ (antToMap ant₂ w).getD (Classical.arbitrary _)
  have hs₂ p (hp : p ∈ ant₂) : s₂ p.1 = p.2 :=
    by simp [s₂, (antToMap_eq_some_iff hcons₂ p.1 p.2).mpr hp]
  have hsat {a : List (Σ w : sig.Dom, sig.Ran w)} {s : Assignment sig} (h : ∀ p ∈ a, s p.1 = p.2) :
      (FormulaCO.eqSeq sig a).ModelsGCT {⟨s, ⟨∅, fun _ ↦ ∅, fun _ h ↦ h, fun _ _ ↦ rfl,
        fun _ _ ↦ Classical.arbitrary _, fun _ _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩,
        fun _ hv ↦ (TransGen.head'_iff.mp hv).elim fun _ ⟨h, _⟩ ↦ h, fun _ h ↦ h.elim⟩} :=
    (FormulaCO.modelsGCT_eqSeq _ a).mpr (by rintro _ rfl; exact h)
  have hs₁ p (hp : p ∈ ant₁) : s₂ p.1 = p.2 := (FormulaCO.modelsGCT_eqSeq _ ant₁).mp
    (h21 _ fun _ h ↦ (Set.mem_singleton_iff.mp h) ▸ hsat hs₂) _ (Set.mem_singleton _) p hp
  have hcons₁ : IsConsistentAnt ant₁ := fun ⟨_, _⟩ hp ⟨_, _⟩ hq hpq ↦ by
    dsimp at hpq; subst hpq; exact (hs₁ _ hp).symm.trans (hs₁ _ hq)
  have hdir {a b : List (Σ w : sig.Dom, sig.Ran w)} (hsb : ∀ p ∈ b, s₂ p.1 = p.2)
      (hsa : ∀ p ∈ a, s₂ p.1 = p.2) (hba : FormulaCO.SemEntailsGCT {FormulaCO.eqSeq sig b}
        (FormulaCO.eqSeq sig a)) {w : sig.Dom} (hnsub : ¬ Subsingleton (sig.Ran w)) :
      w ∈ antVars a → w ∈ antVars b := fun ⟨x, hx⟩ ↦ Classical.byContradiction fun hnw ↦ by
    obtain ⟨y, hy⟩ := @exists_ne _ (not_subsingleton_iff_nontrivial.mp hnsub) (s₂ w)
    have hm := (FormulaCO.modelsGCT_eqSeq _ a).mp (hba _ fun _ h ↦ Set.mem_singleton_iff.mp h ▸
      hsat (a := b) (s := Function.update s₂ w y) fun p hp ↦ by rw [Function.update_of_ne
        (fun e ↦ hnw (by rw [← e]; exact mem_antVars_iff.mpr ⟨p.2, hp⟩)), hsb p hp]) _
      (Set.mem_singleton _) ⟨w, x⟩ hx
    simp only [Function.update_self] at hm; exact hy (hm.trans (hsa ⟨w, x⟩ hx).symm)
  have hvars w (hw : ¬ Subsingleton (sig.Ran w)) : w ∈ antVars ant₁ ↔ w ∈ antVars ant₂ :=
    ⟨hdir hs₂ hs₁ h21 hw, hdir hs₁ hs₂ h12 hw⟩
  refine ⟨hcons₁, fun st ↦ ⟨funext fun w ↦ ?_, ?_⟩⟩
  · refine (wellFounded_transGen_of_isRecursive st.isRec).induction (C := fun w ↦
      (interveneState ant₁ st).assign w = (interveneState ant₂ st).assign w) w fun w ih ↦ ?_
    by_cases hsub : Subsingleton (sig.Ran w); · exact Subsingleton.elim _ _
    have hmap : antToMap ant₁ w = antToMap ant₂ w := by
      by_cases hw : w ∈ antVars ant₁
      · obtain ⟨x₁, hx₁⟩ := mem_antVars_iff.mp hw
        obtain ⟨x₂, hx₂⟩ := mem_antVars_iff.mp ((hvars w hsub).mp hw)
        rw [(antToMap_eq_some_iff hcons₁ w x₁).mpr hx₁, (antToMap_eq_some_iff hcons₂ w x₂).mpr hx₂,
          congrArg some ((hs₁ ⟨w, x₁⟩ hx₁).symm.trans (hs₂ ⟨w, x₂⟩ hx₂))]
      · rw [(antToMap_eq_none_iff_not_mem_antVars ant₁ w).mpr hw,
          (antToMap_eq_none_iff_not_mem_antVars ant₂ w).mpr (mt (hvars w hsub).mpr hw)]
    simp only [interveneState_assign]
    rw [interveneAssign_eq st.eqns st.isRec, interveneAssign_eq st.eqns st.isRec, hmap]
    cases antToMap ant₂ w; swap; · rfl
    by_cases hw : w ∈ st.eqns.endo <;> simp only [hw, ↓reduceIte]
    exact st.eqns.fn_dep w _ _ fun p hp ↦ by simpa [interveneState_assign] using ih p (.single hp)
  · have hsc {w} (hw : w ∈ st.eqns.endo) (hc : w ∉ st.eqns.conVars) : ¬ Subsingleton (sig.Ran w) :=
      fun _ ↦ hc ⟨hw, st.eqns.fn w fun _ ↦ Classical.arbitrary _, fun _ ↦ Subsingleton.elim _ _⟩
    have hsd {a w} : w ∈ (interveneEqns st.eqns a).endo \ (interveneEqns st.eqns a).conVars ↔
        w ∈ st.eqns.endo \ st.eqns.conVars ∧ w ∉ antVars a := by
      simp only [interveneEqns_endo, interveneEqns_conVars, Set.mem_sdiff]; tauto
    refine ⟨by ext w; simp only [interveneState_eqns, hsd]; exact and_congr_right fun h ↦
        not_congr (hvars w (hsc h.1 h.2)), fun w hw s ↦ ?_⟩
    simp only [interveneState_eqns, hsd] at hw
    rw [interveneState_eqns, interveneState_eqns, interveneEqns_fn_of_mem ⟨hw.1.1, hw.2⟩,
      interveneEqns_fn_of_mem ⟨hw.1.1, mt (hvars w (hsc hw.1.1 hw.1.2)).mpr hw.2⟩]

/-- Soundness of `ProvableCO` over generalized causal teams (`Γ ⊢ α → Γ ⊨^g α`). -/
theorem ProvableCO.soundGCT {Γ : Set (FormulaCO sig)} {α : FormulaCO sig}
    (h : ProvableCO Γ α) : FormulaCO.SemEntailsGCT Γ α := by
  induction h with
  | ax hm => exact fun T hΓ ↦ hΓ _ hm
  | valDef _ w =>
    exact fun T _ ↦ (FormulaCO.modelsGCT_iff_singleton _ T).mpr fun st _ ↦
      (FormulaCO.modelsGCT_singleton_bigOr st _).mpr ⟨_, List.mem_map.mpr
        ⟨st.assign w, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩, by simp⟩
  | valUnq hne _ ih => exact fun T hΓ st hst h ↦ hne ((ih T hΓ st hst).symm.trans (h st rfl))
  | andI _ _ i1 i2 => exact fun T hΓ ↦ ⟨i1 T hΓ, i2 T hΓ⟩
  | andEL _ ih => exact fun T hΓ ↦ (ih T hΓ).1
  | andER _ ih => exact fun T hΓ ↦ (ih T hΓ).2
  | orIL _ ih => exact fun T hΓ ↦ ⟨T, ∅, Set.union_empty T, ih T hΓ, FormulaCO.modelsGCT_empty _⟩
  | orIR _ ih => exact fun T hΓ ↦ ⟨∅, T, Set.empty_union T, FormulaCO.modelsGCT_empty _, ih T hΓ⟩
  | orE _ _ _ i0 i1 i2 =>
    intro T hΓ; obtain ⟨T₁, T₂, hU, h1, h2⟩ := i0 T hΓ
    exact hU ▸ FormulaCO.modelsGCT_union (i1 T₁ fun _ h ↦ (Set.mem_insert_iff.mp h).elim (· ▸ h1)
      fun h ↦ FormulaCO.modelsGCT_mono (hU ▸ Set.subset_union_left) (hΓ _ h)) (i2 T₂ fun _ h ↦
      (Set.mem_insert_iff.mp h).elim (· ▸ h2) fun h ↦
        FormulaCO.modelsGCT_mono (hU ▸ Set.subset_union_right) (hΓ _ h))
  | negI _ ih =>
    exact fun T hΓ st hst hα ↦ Set.singleton_ne_empty st
      ((FormulaCO.modelsGCT_bot _).mp (ih {st} fun _ hγ ↦ (Set.mem_insert_iff.mp hγ).elim
        (· ▸ hα) fun h ↦ FormulaCO.modelsGCT_mono (Set.singleton_subset_iff.mpr hst) (hΓ _ h)))
  | negE _ _ i1 i2 =>
    exact fun T hΓ ↦ (FormulaCO.modelsGCT_iff_singleton _ T).mpr fun st h ↦
      (i2 T hΓ st h (FormulaCO.modelsGCT_mono (Set.singleton_subset_iff.mpr h) (i1 T hΓ))).elim
  | raa _ ih =>
    exact fun T hΓ ↦ (FormulaCO.modelsGCT_iff_singleton _ T).mpr fun st hst ↦
      Classical.byContradiction fun hnot ↦ Set.singleton_ne_empty st
        ((FormulaCO.modelsGCT_bot _).mp (ih {st} fun _ hγ ↦ (Set.mem_insert_iff.mp hγ).elim
          (· ▸ (FormulaCO.modelsGCT_neg_singleton _ _).mpr hnot) fun h ↦
            FormulaCO.modelsGCT_mono (Set.singleton_subset_iff.mpr hst) (hΓ _ h)))
  | cfEff hmem =>
    intro T _ hcons _ hst
    obtain ⟨st₀, _, rfl⟩ := mem_interveneGenCausalTeam_iff.mp hst
    simp [interveneAssign_eq st₀.eqns st₀.isRec, (antToMap_eq_some_iff hcons _ _).mpr hmem]
  | @cfI _ ant θ hcf _ _ i1 i2 =>
    intro T hΓ hcons; refine modelsGCT_mp_of_teamComp_eq_of_isCfFree hcf ?_ (i2 T hΓ)
    have hid st (h : st ∈ T) := interveneAssign_eq_self_of_compatible st.isRec hcons st.compat
      ((FormulaCO.modelsGCT_eqSeq T ant).mp (i1 T hΓ) st h)
    ext s; simp only [GenCausalTeam.mem_teamComp_iff, mem_interveneGenCausalTeam_iff]
    exact ⟨fun ⟨st, h, hs⟩ ↦ ⟨_, ⟨st, h, rfl⟩, (hid st h).trans hs⟩,
      fun ⟨_, ⟨st, h, rfl⟩, ha⟩ ↦ ⟨st, h, (hid st h).symm.trans ha⟩⟩
  | exFalsoCf _ hinc => exact fun _ _ hcons ↦ (hinc hcons).elim
  | @cfBotE _ ant _ hcons _ ih =>
    exact fun T hΓ ↦ (Set.eq_empty_iff_forall_notMem.mpr fun st h ↦
      Set.notMem_empty _ ((FormulaCO.modelsGCT_bot _).mp (ih T hΓ hcons) ▸
        mem_interveneGenCausalTeam_iff.mpr ⟨st, h, rfl⟩)) ▸ FormulaCO.modelsGCT_empty _
  | @cfRplA _ ant₁ ant₂ φ _ _ _ ih ih12 ih21 =>
    intro T hΓ hc₂; obtain ⟨hc₁, heqv⟩ := interveneState_equiv_of_semEntailsGCT ih12 ih21 hc₂
    exact (FormulaCO.modelsGCT_equiv ((GenCausalTeam.equiv_iff_forall_exists _ _).mpr
      ⟨by rintro _ ⟨st, h, rfl⟩; exact ⟨_, ⟨st, h, rfl⟩, heqv st⟩,
       by rintro _ ⟨st, h, rfl⟩; exact ⟨_, ⟨st, h, rfl⟩, heqv st⟩⟩)).mp (ih T hΓ hc₁)
  | cfRplC _ _ ih ihc => exact fun T hΓ hc ↦ ihc _ (by rintro _ rfl; exact ih T hΓ hc)
  | cfAndI _ _ i1 i2 => exact fun T hΓ hcons ↦ ⟨i1 T hΓ hcons, i2 T hΓ hcons⟩
  | negCfE _ ih =>
    intro T hΓ hcons st hst hmod; obtain ⟨st₀, hst₀, rfl⟩ := mem_interveneGenCausalTeam_iff.mp hst
    exact ih T hΓ st₀ hst₀ fun _ ↦ by rw [interveneGenCausalTeam_singleton]; exact hmod
  | cfExtr hcons _ ih =>
    intro T hΓ hc; have h₂ := isConsistentAnt_of_subset (fun _ ↦ List.mem_append_right _) hc
    rw [← interveneGenCausalTeam_comp (interveneState_interveneState_of_consistent hcons h₂)]
    exact ih T hΓ hcons h₂
  | cfExp hdisj _ ih =>
    intro T hΓ hc₁ hc₂
    rw [interveneGenCausalTeam_comp (interveneState_interveneState_of_disjoint hdisj hc₁ hc₂)]
    exact ih T hΓ (isConsistentAnt_append_of_disjoint hdisj hc₁ hc₂)
  | recur xs hnd hlen _ ih =>
    intro T hΓ st hst haff
    have hreach k (hk : k < xs.length) (hpos : 0 < k) :
        TransGen st.eqns.causalDigraph.Adj (xs[0]'(by omega)) (xs[k]'hk) := by
      induction k with
      | zero => omega
      | succ k ihk =>
        have hadj := transGen_adj_of_modelsGCT_affects (mt hnd.getElem_inj_iff.mp (by omega))
          (FormulaCO.modelsGCT_mono (Set.singleton_subset_iff.mpr hst) (ih k hk T hΓ))
        rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hkpos
        exacts [hadj, (ihk (by omega) hkpos).trans hadj]
    exact st.isRec _ ((hreach (xs.length - 1) (by omega) (by omega)).trans
      (transGen_adj_of_modelsGCT_affects (mt hnd.getElem_inj_iff.mp (by omega)) haff))

/-- Soundness of `ProvableCO` over causal teams (`Γ ⊢ α → Γ ⊨^c α`). -/
theorem ProvableCO.soundCT {Γ : Set (FormulaCO sig)} {α : FormulaCO sig}
    (h : ProvableCO Γ α) : FormulaCO.SemEntailsCT Γ α :=
  (FormulaCO.semEntailsGCT_iff_semEntailsCT Γ α).mp h.soundGCT

/-! ### Derivable Rules (`derivable_rules_co` (i)–(vii)) and Completeness Helpers -/

private lemma ProvableCO.cfBot_of_and {Γ : Set (FormulaCO sig)}
    {ant : List (Σ w : sig.Dom, sig.Ran w)} {φ ψ} (hcons : IsConsistentAnt ant)
    (h1 : ProvableCO Γ (.cf ant φ)) (h2 : ProvableCO Γ (.cf ant (.neg φ))) : ProvableCO Γ ψ :=
  botE (cfBotE hcons (cfRplC (cfAndI h1 h2)
    (negE (andEL (ax (Set.mem_singleton _))) (andER (ax (Set.mem_singleton _))))))

theorem ProvableCO.cf_of_empty_provable {Γ : Set (FormulaCO sig)}
    (ant : List (Σ w : sig.Dom, sig.Ran w)) {φ : FormulaCO sig} (h : ProvableCO ∅ φ) :
    ProvableCO Γ (.cf ant φ) := cfRplC (match ant with
  | [] => cfI FormulaCO.isCfFree_top (FormulaCO.eqSeq_nil.symm ▸ top Γ) (top Γ)
  | _ :: _ => cfRplC (cfEff List.mem_cons_self) (top _)) (h.mono (Set.empty_subset _))

/-- Derivable rule (ii): counterfactual uniqueness (`ant □→ w = y ⊢ ant □→ w ≠ y'`). -/
theorem ProvableCO.cfUnq {Γ : Set (FormulaCO sig)} {ant} {w : sig.Dom} {y y' : sig.Ran w}
    (hne : y ≠ y') (h : ProvableCO Γ (.cf ant (.eq w y))) : ProvableCO Γ (.cf ant (.neq w y')) :=
  cfRplC h (valUnq hne (ax (Set.mem_singleton _)))

/-- Derivable rule (iv): extracting left and right conjuncts from a counterfactual consequent. -/
theorem ProvableCO.cfExtrConjL {Γ : Set (FormulaCO sig)} {ant φ ψ}
    (h : ProvableCO Γ (.cf ant (.and φ ψ))) : ProvableCO Γ (.cf ant φ) :=
  cfRplC h (andEL (ax (Set.mem_singleton _)))

theorem ProvableCO.cfExtrConjR {Γ : Set (FormulaCO sig)} {ant φ ψ}
    (h : ProvableCO Γ (.cf ant (.and φ ψ))) : ProvableCO Γ (.cf ant ψ) :=
  cfRplC h (andER (ax (Set.mem_singleton _)))

/-- Derivable rule (v): pulling negation out of a counterfactual with consistent antecedent. -/
theorem ProvableCO.cfExtrNeg {Γ : Set (FormulaCO sig)} {ant : List (Σ w : sig.Dom, sig.Ran w)} {α}
    (hcons : IsConsistentAnt ant) (h : ProvableCO Γ (.cf ant (.neg α))) :
    ProvableCO Γ (.neg (.cf ant α)) :=
  negI (cfBot_of_and hcons (ax (Set.mem_insert _ _)) (h.mono (Set.subset_insert _ _)))

/-- Derivable rule (vi): distributing counterfactual over tensor disjunction (`↔`). -/
theorem ProvableCO.cfOrDst_mp {Γ : Set (FormulaCO sig)} {ant φ ψ}
    (h : ProvableCO Γ (.cf ant (.or φ ψ))) : ProvableCO Γ (.or (.cf ant φ) (.cf ant ψ)) := by
  by_cases hc : IsConsistentAnt ant; swap; · exact orIL (exFalsoCf φ hc)
  refine raa (cfBotE hc (cfRplC (cfAndI (h.mono (Set.subset_insert _ _)) (cfAndI
    (negCfE (negI (negE (orIL (ax (Set.mem_insert _ _))) (ax (Set.mem_insert_of_mem _
      (Set.mem_insert _ _)))))) (negCfE (negI (negE (orIR (ax (Set.mem_insert _ _)))
      (ax (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))))))) ?_))
  have ha := ax (Set.mem_singleton (.and (.or φ ψ) (.and (.neg φ) (.neg ψ))))
  exact orE (andEL ha) (negE (ax (Set.mem_insert _ _)) (andEL (andER (ha.mono
    (Set.subset_insert _ _))))) (negE (ax (Set.mem_insert _ _)) (andER (andER (ha.mono
    (Set.subset_insert _ _)))))

theorem ProvableCO.cfOrDst_mpr {Γ : Set (FormulaCO sig)} {ant φ ψ}
    (h : ProvableCO Γ (.or (.cf ant φ) (.cf ant ψ))) : ProvableCO Γ (.cf ant (.or φ ψ)) :=
  orE h (cfRplC (ax (Set.mem_insert _ _)) (orIL (ax (Set.mem_singleton _))))
    (cfRplC (ax (Set.mem_insert _ _)) (orIR (ax (Set.mem_singleton _))))

theorem ProvableCO.cfOrDst_iff {Γ : Set (FormulaCO sig)} {ant φ ψ} :
    ProvableCO Γ (.cf ant (.or φ ψ)) ↔ ProvableCO Γ (.or (.cf ant φ) (.cf ant ψ)) :=
  ⟨cfOrDst_mp, cfOrDst_mpr⟩

theorem ProvableCO.bigAnd_iff {Γ : Set (FormulaCO sig)} {l : List (FormulaCO sig)} :
    ProvableCO Γ (FormulaCO.bigAnd sig l) ↔ ∀ φ ∈ l, ProvableCO Γ φ := match l with
  | [] => by simpa using top Γ
  | [φ] => by simp
  | φ :: ψ :: rest => by
    have ih := bigAnd_iff (Γ := Γ) (l := ψ :: rest)
    simp only [List.mem_cons, forall_eq_or_imp] at ih ⊢
    exact ⟨fun h ↦ ⟨andEL h, ih.mp (andER h)⟩, fun ⟨h1, h2⟩ ↦ andI h1 (ih.mpr h2)⟩

theorem ProvableCO.bigOrI {Γ : Set (FormulaCO sig)} {l : List (FormulaCO sig)} {φ : FormulaCO sig}
    (hmem : φ ∈ l) (h : ProvableCO Γ φ) : ProvableCO Γ (FormulaCO.bigOr sig l) := match l with
  | [] => (List.not_mem_nil hmem).elim
  | [_] => (List.mem_singleton.mp hmem) ▸ h
  | _ :: _ :: _ => (List.mem_cons.mp hmem).elim (· ▸ orIL h) fun hm ↦ orIR (bigOrI hm h)

theorem ProvableCO.bigOrE {Γ : Set (FormulaCO sig)} {l α}
    (h : ProvableCO Γ (FormulaCO.bigOr sig l)) (hbr : ∀ φ ∈ l, ProvableCO (insert φ Γ) α) :
    ProvableCO Γ α := match l with
  | [] => botE h
  | [φ] => cut h (hbr φ List.mem_cons_self)
  | φ :: _ :: _ => orE h (hbr φ List.mem_cons_self) (bigOrE (ax (Set.mem_insert _ _)) fun χ hχ ↦
      (hbr χ (List.mem_cons_of_mem _ hχ)).mono (Set.insert_subset_insert (Set.subset_insert _ _)))

theorem ProvableCO.eqSeq_mem {Γ : Set (FormulaCO sig)} {ant : List (Σ w : sig.Dom, sig.Ran w)}
    {p : Σ w : sig.Dom, sig.Ran w} (hp : p ∈ ant) (h : ProvableCO Γ (FormulaCO.eqSeq sig ant)) :
    ProvableCO Γ (.eq p.1 p.2) := match ant with
  | [] => (List.not_mem_nil hp).elim
  | [_] => (List.mem_singleton.mp hp) ▸ h
  | _ :: _ :: _ => (List.mem_cons.mp hp).elim (· ▸ andEL h) fun hp' ↦ eqSeq_mem hp' (andER h)

theorem ProvableCO.eqSeq_of_forall_mem {Γ : Set (FormulaCO sig)}
    {ant : List (Σ w : sig.Dom, sig.Ran w)} (h : ∀ p ∈ ant, ProvableCO Γ (.eq p.1 p.2)) :
    ProvableCO Γ (FormulaCO.eqSeq sig ant) := match ant with
  | [] => top Γ
  | [p] => h p List.mem_cons_self
  | p :: _ :: _ => andI (h p List.mem_cons_self)
      (eqSeq_of_forall_mem fun r hr ↦ h r (List.mem_cons_of_mem _ hr))

theorem ProvableCO.eqSeq_of_perm {Γ : Set (FormulaCO sig)}
    {ant₁ ant₂ : List (Σ w : sig.Dom, sig.Ran w)} (hperm : ant₁.Perm ant₂)
    (h : ProvableCO Γ (FormulaCO.eqSeq sig ant₁)) : ProvableCO Γ (FormulaCO.eqSeq sig ant₂) :=
  eqSeq_of_forall_mem fun _ hp ↦ eqSeq_mem (hperm.symm.subset hp) h

theorem ProvableCO.cfRplA_subset_iff {Γ : Set (FormulaCO sig)}
    {ant₁ ant₂ : List (Σ w : sig.Dom, sig.Ran w)} {φ}
    (h12 : ∀ p ∈ ant₂, p ∈ ant₁) (h21 : ∀ p ∈ ant₁, p ∈ ant₂) :
    ProvableCO Γ (.cf ant₁ φ) ↔ ProvableCO Γ (.cf ant₂ φ) :=
  let d12 := eqSeq_of_forall_mem fun p hp ↦ eqSeq_mem (h12 p hp) (ax (Set.mem_singleton _))
  let d21 := eqSeq_of_forall_mem fun p hp ↦ eqSeq_mem (h21 p hp) (ax (Set.mem_singleton _))
  ⟨fun h ↦ cfRplA h d12 d21, fun h ↦ cfRplA h d21 d12⟩

/-- Derivable rule (iii): composition (`ant □→ W = w, ant □→ θ ⊢ (ant ++ [⟨W, w⟩]) □→ θ`). -/
theorem ProvableCO.cfCmp {Γ : Set (FormulaCO sig)} {ant} {W : sig.Dom} {w : sig.Ran W}
    {θ : FormulaCO sig} (hcf : θ.IsCfFree) (hW : ProvableCO Γ (.cf ant (.eq W w)))
    (hθ : ProvableCO Γ (.cf ant θ)) : ProvableCO Γ (.cf (ant ++ [⟨W, w⟩]) θ) := by
  by_cases hmem : W ∈ antVars ant
  · obtain ⟨w', hw'⟩ := mem_antVars_iff.mp hmem
    by_cases heqw : w' = w
    · subst heqw; exact (cfRplA_subset_iff (fun _ hp ↦ (List.mem_append.mp hp).elim id
        fun hp' ↦ List.mem_singleton.mp hp' ▸ hw') fun _ ↦ List.mem_append_left _).mp hθ
    · exact exFalsoCf θ fun hc ↦ heqw (hc ⟨W, w'⟩ (List.mem_append_left _ hw')
        ⟨W, w⟩ (List.mem_append_right _ List.mem_cons_self) rfl)
  · by_cases hcons : IsConsistentAnt ant; swap
    · exact exFalsoCf θ fun hc ↦
        hcons (isConsistentAnt_of_subset (fun _ ↦ List.mem_append_left _) hc)
    refine (cfRplA_subset_iff ?_ ?_).mp (cfExtr hcons (cfRplC (cfAndI hW hθ) (cfI
      (ant := [⟨W, w⟩]) hcf (andEL (ax (Set.mem_singleton _)))
      (andER (ax (Set.mem_singleton _)))))) <;> intro ⟨pw, px⟩ hp <;> simp only
      [List.mem_append, mem_antDiff_iff, List.map_cons, List.map_nil, List.mem_singleton] at hp ⊢
    · exact hp.elim (fun h ↦ Or.inl ⟨h, fun heq ↦ by subst heq; exact hmem ⟨px, h⟩⟩) Or.inr
    · exact hp.elim (fun h ↦ Or.inl h.1) Or.inr

theorem ProvableCO.cfBigOrDst {Γ : Set (FormulaCO sig)} {ant} {l : List (FormulaCO sig)}
    (hl : l ≠ []) (h : ProvableCO Γ (.cf ant (FormulaCO.bigOr sig l))) :
    ProvableCO Γ (FormulaCO.bigOr sig (l.map (.cf ant))) := match l with
  | [] => (hl rfl).elim
  | [_] => h
  | _ :: ψ :: rest => orE (cfOrDst_mp h) (orIL (ax (Set.mem_insert _ _)))
      (orIR (cfBigOrDst (List.cons_ne_nil ψ rest) (ax (Set.mem_insert _ _))))

/-- Derivable rule (vii): counterfactual definiteness (`⊢ bigOr_{y ∈ Ran(w)} (ant □→ w = y)`). -/
theorem ProvableCO.cfValDef (Γ : Set (FormulaCO sig))
    (ant : List (Σ w : sig.Dom, sig.Ran w)) (w : sig.Dom) : ProvableCO Γ (FormulaCO.bigOr sig
      ((Finset.univ : Finset (sig.Ran w)).toList.map fun y ↦ .cf ant (.eq w y))) := by
  simpa only [List.map_map, Function.comp_def] using cfBigOrDst (by simp
    [Finset.univ_nonempty.ne_empty]) (cf_of_empty_provable ant (valDef (∅ : Set _) w) (Γ := Γ))

theorem ProvableCO.cfBigAndI {Γ : Set (FormulaCO sig)} {ant} {l : List (FormulaCO sig)}
    (h : ∀ φ ∈ l, ProvableCO Γ (.cf ant φ)) : ProvableCO Γ (.cf ant (FormulaCO.bigAnd sig l)) :=
  match l with
  | [] => cf_of_empty_provable ant (top ∅)
  | [φ] => h φ List.mem_cons_self
  | φ :: _ :: _ =>
    cfAndI (h φ List.mem_cons_self) (cfBigAndI fun χ hχ ↦ h χ (List.mem_cons_of_mem _ hχ))

/-- Cancellation of a derived equality in a counterfactual antecedent (`cfCancel`). -/
theorem ProvableCO.cfCancel {Γ : Set (FormulaCO sig)} {ant : List (Σ w : sig.Dom, sig.Ran w)}
    {W V : sig.Dom} {w : sig.Ran W} {v : sig.Ran V} (hcons : IsConsistentAnt ant)
    (hW : ProvableCO Γ (.cf ant (.eq W w)))
    (hV : ProvableCO Γ (.cf (ant ++ [⟨W, w⟩]) (.eq V v))) :
    ProvableCO Γ (.cf ant (.eq V v)) := by
  by_cases hcons' : IsConsistentAnt (ant ++ [⟨W, w⟩])
  · refine bigOrE (cfValDef Γ ant V) fun φ hφ ↦ ?_
    obtain ⟨v', _, rfl⟩ := List.mem_map.mp hφ
    by_cases hv : v' = v
    · subst hv; exact ax (Set.mem_insert _ _)
    · exact cfBot_of_and hcons' (cfCmp (FormulaCO.isCfFree_eq V v')
        (hW.mono (Set.subset_insert _ _)) (ax (Set.mem_insert _ _)))
        (cfUnq (Ne.symm hv) (hV.mono (Set.subset_insert _ _)))
  · rcases hmap : antToMap ant W with _ | x
    · exact (hcons' (isConsistentAnt_append_of_disjoint (Set.disjoint_left.mpr fun u h1 ⟨_, hy⟩ ↦ by
        obtain rfl := congrArg Sigma.fst (List.mem_singleton.mp hy)
        exact (antToMap_eq_none_iff_not_mem_antVars ant u).mp hmap h1)
        hcons (isConsistentAnt_singleton _))).elim
    · have hx : ⟨W, x⟩ ∈ ant := (antToMap_eq_some_iff hcons W x).mp hmap
      by_cases hxw : x = w
      · subst hxw; exact (hcons' (isConsistentAnt_of_subset (fun p hp ↦ (List.mem_append.mp hp).elim
          id fun hm ↦ (List.mem_singleton.mp hm).symm ▸ hx) hcons)).elim
      · exact cfBot_of_and hcons (cfEff hx) (cfUnq (Ne.symm hxw) hW)

end DeductionCO

end Papers.arxiv_2201_08750
