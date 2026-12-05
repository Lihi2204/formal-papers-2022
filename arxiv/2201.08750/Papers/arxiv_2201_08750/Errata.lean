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
public import Papers.arxiv_2201_08750.DeductionCO

/-!
# Counterexamples for Source Discrepancies (`arXiv:2201.08750v1`)

Counterexamples on genuine `CausalSignature`, `CausalEqns`, `RecCausalState`, and `CausalTeam`
objects for three statement discrepancies in `BarberoYang.tex`
(`arXiv:2201.08750v1`):

1. **Unconditioned `Recur` (, L2721–2745)**: without `Xᵢ ≠ Xⱼ` (`i ≠ j`),
   `k = 2` `Recur` fails for `X₁ = X₂ = PUnit.unit` over `sigBool1`.
2. **Single-variable `cf`-undefinability (, L2559–2561)**: assuming only
   `∃ V, 2 ≤ |Ran(V)|` (`sigBool1`, `sigMixed2`), every `FormulaCO` formula is equivalent over
   both `GenCausalTeam` and `CausalTeam` to a `cf`-free `FormulaCO` formula.
3. **Causal-team flatness without `≈`-closure ( / ,
   L2008–2012)**: over `sigBool2`, both directions of `CTClass.IsFlat K ↔ (.empty ∈ K ∧
   K.IsDownwardClosed ∧ K.IsUnionClosed)` fail without `CTClass.IsEquivClosed`.

## Main declarations

- `sigBool1`, `sigMixed2`, `sigBool2`, `exoEqns`, `erratum1State`, `erratum1Team`
- `erratum1_affects_modelsGCT`, `erratum1_not_neg_affects_modelsGCT`, `erratum1_affects_modelsCT`,
  `erratum1_not_neg_affects_modelsCT`, `erratum1_not_semEntailsGCT_recur_uncond`,
  `erratum1_not_semEntailsCT_recur_uncond`
- `exists_isCfFree_semEquiv_of_not_two_vars`, `sigBool1_*`, `sigMixed2_*`
- `erratum3Eqns`, `K_flat_not_union*`, `K_union_not_flat*`
-/

@[expose] public section

namespace Papers.arxiv_2201_08750

universe u v

/-! ### Shared Concrete Signatures and Exogenous Equations -/

/-- One-variable Boolean causal signature (`Dom := PUnit`, `Ran _ := Bool`). -/
abbrev sigBool1 : CausalSignature.{0, 0} where
  Dom := PUnit; Ran _ := Bool
  fintypeDom := inferInstance; nonemptyDom := ⟨PUnit.unit⟩
  fintypeRan _ := inferInstance; nonemptyRan _ := ⟨true⟩

/-- Two-variable mixed signature (`Dom := Bool`, `Ran true := Bool`, `Ran false := PUnit`). -/
def sigMixed2 : CausalSignature.{0, 0} where
  Dom := Bool
  Ran | true => Bool | false => PUnit
  fintypeDom := inferInstance; nonemptyDom := ⟨true⟩
  fintypeRan | true => inferInstance | false => inferInstance
  nonemptyRan | true => ⟨true⟩ | false => ⟨PUnit.unit⟩

/-- Two-variable Boolean causal signature (`Dom := Bool`, `Ran _ := Bool`). -/
abbrev sigBool2 : CausalSignature.{0, 0} where
  Dom := Bool; Ran _ := Bool
  fintypeDom := inferInstance; nonemptyDom := ⟨true⟩
  fintypeRan _ := inferInstance; nonemptyRan _ := ⟨true⟩

private lemma isRecursive_of_pa_empty {sig : CausalSignature.{u, v}} {F : CausalEqns sig}
    (hpa : ∀ w, F.pa w = ∅) : F.IsRecursive := by
  rw [CausalEqns.isRecursive_iff]; intro w hc
  cases hc with
  | single h | tail _ h => rw [CausalEqns.causalDigraph_adj, hpa] at h; exact h

/-- Purely exogenous structural equation system over `sig` (`endo = ∅`). -/
noncomputable def exoEqns (sig : CausalSignature.{u, v}) : CausalEqns sig where
  endo := ∅; pa _ := ∅; self_not_mem_pa _ h := h; pa_exo _ _ := rfl
  fn w _ := Classical.arbitrary (sig.Ran w); fn_dep _ _ _ _ := rfl; fn_exo _ _ _ := rfl

/-- `exoEqns sig` is recursive. -/
theorem exoEqns_isRecursive (sig : CausalSignature.{u, v}) : (exoEqns sig).IsRecursive :=
  isRecursive_of_pa_empty fun _ ↦ rfl

/-- Every assignment over `sig` is compatible with `exoEqns sig`. -/
theorem exoEqns_compatible (sig : CausalSignature.{u, v}) (s : Assignment sig) :
    (exoEqns sig).Compatible s :=
  fun _ hw ↦ (Set.notMem_empty _ hw).elim

/-! ### Erratum 1 (`co-system-df`, L2721–2745): Unconditioned `Recur` -/

/-- Witness recursive causal state over `sigBool1` with exogenous equations and `s _ = true`. -/
noncomputable def erratum1State : RecCausalState sigBool1 where
  assign := fun _ ↦ true; eqns := exoEqns sigBool1
  isRec := exoEqns_isRecursive sigBool1; compat := exoEqns_compatible sigBool1 (fun _ ↦ true)

/-- Singleton causal team over `sigBool1` corresponding to `erratum1State`. -/
noncomputable def erratum1Team : CausalTeam sigBool1 :=
  CausalTeam.singleton (fun _ ↦ true) (exoEqns sigBool1)
    (exoEqns_isRecursive sigBool1) (exoEqns_compatible sigBool1 (fun _ ↦ true))

/-- Over `sigBool1`, `{erratum1State}` satisfies `PUnit.unit ⇝ PUnit.unit`. -/
theorem erratum1_affects_modelsGCT :
    (affects sigBool1 PUnit.unit PUnit.unit).ModelsGCT {erratum1State} := by
  rw [modelsGCT_singleton_affects]
  have hval (b : Bool) : (interveneState (sig := sigBool1) [⟨PUnit.unit, b⟩]
      (interveneState (sig := sigBool1) (antOfFinset ∅ fun _ ↦ true) erratum1State)).assign
      PUnit.unit = b := by
    rw [interveneState_assign, interveneAssign_eq,
      (antToMap_eq_some_iff (sig := sigBool1) (isConsistentAnt_singleton _)
        PUnit.unit b).mpr List.mem_cons_self]
  exact ⟨∅, fun _ ↦ true, true, false, true, false,
    Finset.notMem_empty _, Finset.notMem_empty _, by decide, by decide, hval true, hval false⟩

/-- Over `sigBool1`, `{erratum1State}` does not satisfy `¬(PUnit.unit ⇝ PUnit.unit)`. -/
theorem erratum1_not_neg_affects_modelsGCT :
    ¬ (FormulaCO.neg (affects sigBool1 PUnit.unit PUnit.unit)).ModelsGCT {erratum1State} := by
  rw [FormulaCO.modelsGCT_neg_singleton]; exact not_not.mpr erratum1_affects_modelsGCT

/-- Over `sigBool1`, `erratum1Team` satisfies `PUnit.unit ⇝ PUnit.unit`. -/
theorem erratum1_affects_modelsCT :
    (affects sigBool1 PUnit.unit PUnit.unit).ModelsCT erratum1Team := by
  rw [FormulaCO.modelsCT_iff_modelsGCT_toGen, erratum1Team, CausalTeam.toGen_singleton]
  exact erratum1_affects_modelsGCT

/-- Over `sigBool1`, `erratum1Team` does not satisfy `¬(PUnit.unit ⇝ PUnit.unit)`. -/
theorem erratum1_not_neg_affects_modelsCT :
    ¬ (FormulaCO.neg (affects sigBool1 PUnit.unit PUnit.unit)).ModelsCT erratum1Team := by
  intro h; rw [erratum1Team, FormulaCO.modelsCT_neg_singleton] at h
  exact h erratum1_affects_modelsCT

/-- Unconditioned `k = 2` `Recur` fails semantically over generalized causal teams (`X₁ = X₂`). -/
theorem erratum1_not_semEntailsGCT_recur_uncond :
    ¬ FormulaCO.SemEntailsGCT {affects sigBool1 PUnit.unit PUnit.unit}
      (FormulaCO.neg (affects sigBool1 PUnit.unit PUnit.unit)) := fun h ↦
  erratum1_not_neg_affects_modelsGCT
    (h {erratum1State} fun _ hm ↦ (Set.mem_singleton_iff.mp hm) ▸ erratum1_affects_modelsGCT)

/-- Unconditioned `k = 2` `Recur` fails semantically over causal teams (`X₁ = X₂`). -/
theorem erratum1_not_semEntailsCT_recur_uncond :
    ¬ FormulaCO.SemEntailsCT {affects sigBool1 PUnit.unit PUnit.unit}
      (FormulaCO.neg (affects sigBool1 PUnit.unit PUnit.unit)) := fun h ↦
  erratum1_not_neg_affects_modelsCT
    (h erratum1Team fun _ hm ↦ (Set.mem_singleton_iff.mp hm) ▸ erratum1_affects_modelsCT)

/-! ### Erratum 2 (`SECCOEXPR`, L2559–2561): Single-Variable `cf`-Undefinability -/

/-- Whenever at most one variable in `sig` has range cardinality `≥ 2`, every `FormulaCO` formula
is equivalent over both `GenCausalTeam` and `CausalTeam` to a `cf`-free `FormulaCO` formula. -/
theorem exists_isCfFree_semEquiv_of_not_two_vars {sig : CausalSignature.{u, v}}
    (hno2 : ¬ ∃ u v : sig.Dom,
      u ≠ v ∧ 2 ≤ Fintype.card (sig.Ran u) ∧ 2 ≤ Fintype.card (sig.Ran v))
    (α : FormulaCO sig) :
    ∃ θ : FormulaCO sig, θ.IsCfFree ∧ α.SemEquivGCT θ ∧ α.SemEquivCT θ := by
  let mkExo : Assignment sig → RecCausalState sig := fun s ↦
    ⟨s, exoEqns sig, exoEqns_isRecursive sig, exoEqns_compatible sig s⟩
  let sat : Set (Assignment sig) := {s | α.ModelsGCT {mkExo s}}
  have hGCT : α.SemEquivGCT (thetaFormula sat) := by
    have hsim (F : CausalEqns sig) (hFr : F.IsRecursive) : F.Similar (exoEqns sig) := by
      by_contra hnsim
      exact hno2 ((exists_not_similar_iff_two_vars_ge_two sig).mp
        ⟨F, exoEqns sig, hFr, exoEqns_isRecursive sig, hnsim⟩)
    have hsat (st : RecCausalState sig) : α.ModelsGCT {st} ↔ st.assign ∈ sat :=
      FormulaCO.modelsGCT_equiv ((GenCausalTeam.equiv_singleton_iff st (mkExo st.assign)).mpr
        ⟨rfl, hsim st.eqns st.isRec⟩)
    intro T
    rw [FormulaCO.modelsGCT_iff_singleton α T, modelsGCT_thetaFormula T sat]
    exact ⟨fun h s hs ↦ let ⟨st, hst, ha⟩ := GenCausalTeam.mem_teamComp_iff.mp hs
        ha ▸ (hsat st).mp (h st hst),
      fun h st hst ↦ (hsat st).mpr (h (GenCausalTeam.mem_teamComp_iff.mpr ⟨st, hst, rfl⟩))⟩
  refine ⟨thetaFormula sat, isCfFree_thetaFormula sat, hGCT, fun T ↦ ?_⟩
  rw [FormulaCO.modelsCT_iff_modelsGCT_toGen, FormulaCO.modelsCT_iff_modelsGCT_toGen]
  exact hGCT T.toGen

/-- `sigBool1` satisfies `∃ V, 2 ≤ |Ran(V)|`. -/
theorem sigBool1_exists_range_ge_two :
    ∃ V : sigBool1.Dom, 2 ≤ Fintype.card (sigBool1.Ran V) :=
  ⟨PUnit.unit, by rw [Fintype.card_bool]⟩

private lemma sigBool1_not_two_vars_ge_two :
    ¬ ∃ u v : sigBool1.Dom,
      u ≠ v ∧ 2 ≤ Fintype.card (sigBool1.Ran u) ∧ 2 ≤ Fintype.card (sigBool1.Ran v) :=
  fun ⟨u, v, huv, _⟩ ↦ huv (Subsingleton.elim u v)

/-- Every `FormulaCO` formula over `sigBool1` is equivalent over both semantics to a `cf`-free
formula. -/
theorem sigBool1_every_formula_cfFree (α : FormulaCO sigBool1) :
    ∃ θ : FormulaCO sigBool1, θ.IsCfFree ∧ α.SemEquivGCT θ ∧ α.SemEquivCT θ :=
  exists_isCfFree_semEquiv_of_not_two_vars sigBool1_not_two_vars_ge_two α

/-- Every `CO`-definable `GCTClass` over `sigBool1` is definable by a `cf`-free formula. -/
theorem sigBool1_no_cf_undefinable_GCT (K : GCTClass sigBool1) (hdef : K.DefinableByCO) :
    ∃ θ : FormulaCO sigBool1, θ.IsCfFree ∧ K = {T | θ.ModelsGCT T} := by
  obtain ⟨α, rfl⟩ := hdef; obtain ⟨θ, hcf, h, -⟩ := sigBool1_every_formula_cfFree α
  exact ⟨θ, hcf, Set.ext fun T ↦ h T⟩

/-- Every `CO`-definable `CTClass` over `sigBool1` is definable by a `cf`-free formula. -/
theorem sigBool1_no_cf_undefinable_CT (K : CTClass sigBool1) (hdef : K.DefinableByCO) :
    ∃ θ : FormulaCO sigBool1, θ.IsCfFree ∧ K = {T | θ.ModelsCT T} := by
  obtain ⟨α, rfl⟩ := hdef; obtain ⟨θ, hcf, -, h⟩ := sigBool1_every_formula_cfFree α
  exact ⟨θ, hcf, Set.ext fun T ↦ h T⟩

private def sigMixed2True : sigMixed2.Dom := (true : Bool)
private def sigMixed2False : sigMixed2.Dom := (false : Bool)

/-- `sigMixed2` satisfies `∃ V, 2 ≤ |Ran(V)|`. -/
theorem sigMixed2_exists_range_ge_two :
    ∃ V : sigMixed2.Dom, 2 ≤ Fintype.card (sigMixed2.Ran V) := by
  refine ⟨sigMixed2True, ?_⟩
  have e : sigMixed2.Ran sigMixed2True ≃ Bool := Equiv.refl _
  rw [Fintype.card_congr e, Fintype.card_bool]

private lemma sigMixed2_not_two_vars_ge_two :
    ¬ ∃ u v : sigMixed2.Dom,
      u ≠ v ∧ 2 ≤ Fintype.card (sigMixed2.Ran u) ∧ 2 ≤ Fintype.card (sigMixed2.Ran v) := by
  rintro ⟨u, v, huv, hu, hv⟩
  have hfalse : Fintype.card (sigMixed2.Ran sigMixed2False) = 1 :=
    (Fintype.card_congr (Equiv.refl PUnit : sigMixed2.Ran sigMixed2False ≃ PUnit)).trans
      Fintype.card_punit
  have hcases (w : sigMixed2.Dom) : w = sigMixed2True ∨ w = sigMixed2False :=
    Bool.eq_false_or_eq_true w
  rcases hcases u with rfl | rfl <;> rcases hcases v with rfl | rfl
  · exact huv rfl
  · rw [hfalse] at hv; omega
  · rw [hfalse] at hu; omega
  · exact huv rfl

/-- Every `FormulaCO` formula over `sigMixed2` is equivalent over both semantics to a `cf`-free
formula. -/
theorem sigMixed2_every_formula_cfFree (α : FormulaCO sigMixed2) :
    ∃ θ : FormulaCO sigMixed2, θ.IsCfFree ∧ α.SemEquivGCT θ ∧ α.SemEquivCT θ :=
  exists_isCfFree_semEquiv_of_not_two_vars sigMixed2_not_two_vars_ge_two α

/-- Every `CO`-definable `GCTClass` over `sigMixed2` is definable by a `cf`-free formula. -/
theorem sigMixed2_no_cf_undefinable_GCT (K : GCTClass sigMixed2) (hdef : K.DefinableByCO) :
    ∃ θ : FormulaCO sigMixed2, θ.IsCfFree ∧ K = {T | θ.ModelsGCT T} := by
  obtain ⟨α, rfl⟩ := hdef; obtain ⟨θ, hcf, h, -⟩ := sigMixed2_every_formula_cfFree α
  exact ⟨θ, hcf, Set.ext fun T ↦ h T⟩

/-- Every `CO`-definable `CTClass` over `sigMixed2` is definable by a `cf`-free formula. -/
theorem sigMixed2_no_cf_undefinable_CT (K : CTClass sigMixed2) (hdef : K.DefinableByCO) :
    ∃ θ : FormulaCO sigMixed2, θ.IsCfFree ∧ K = {T | θ.ModelsCT T} := by
  obtain ⟨α, rfl⟩ := hdef; obtain ⟨θ, hcf, -, h⟩ := sigMixed2_every_formula_cfFree α
  exact ⟨θ, hcf, Set.ext fun T ↦ h T⟩

/-! ### Erratum 3 (`SUBSCT` / `SECCOEXPR`, L2008–2012): Flatness without `≈`-Closure -/

/-- Structural equation system `F₁` over `sigBool2` (`endo = {true}`, constant `true`). -/
noncomputable def erratum3Eqns : CausalEqns sigBool2 where
  endo := {true}; pa _ := ∅; self_not_mem_pa _ h := h; pa_exo _ _ := rfl
  fn w _ := if w = true then true else Classical.arbitrary Bool
  fn_dep _ _ _ _ := rfl
  fn_exo w hw _ := by cases w with | false => rfl | true => exact absurd rfl hw

/-- `erratum3Eqns` is recursive. -/
theorem erratum3Eqns_isRecursive : erratum3Eqns.IsRecursive :=
  isRecursive_of_pa_empty fun _ ↦ rfl

/-- `true ∈ erratum3Eqns.conVars`. -/
theorem erratum3Eqns_true_mem_conVars : true ∈ erratum3Eqns.conVars := by
  rw [CausalEqns.mem_conVars_iff]; exact ⟨rfl, true, fun _ ↦ rfl⟩

/-- Constant `true` assignment `s₀` over `sigBool2`. -/
def erratum3Assign₀ : Assignment sigBool2 := fun _ ↦ true

/-- Identity assignment `s₁` over `sigBool2`. -/
def erratum3Assign₁ : Assignment sigBool2 := fun b ↦ b

private lemma erratum3Assign_ne : erratum3Assign₀ ≠ erratum3Assign₁ := fun h ↦ by
  cases congrFun h false

/-- `erratum3Assign₀` is compatible with `erratum3Eqns`. -/
theorem erratum3Eqns_compat_assign₀ : erratum3Eqns.Compatible erratum3Assign₀ := fun _ hw ↦ by
  subst (hw : _ = true); rfl

/-- `erratum3Assign₁` is compatible with `erratum3Eqns`. -/
theorem erratum3Eqns_compat_assign₁ : erratum3Eqns.Compatible erratum3Assign₁ := fun _ hw ↦ by
  subst (hw : _ = true); rfl

private def eqnsOpt {sig : CausalSignature.{u, v}} (T : CausalTeam sig) : Option (CausalEqns sig) :=
  match T with | .empty => none | .ofNonempty _ _ F _ _ => some F

private lemma eqns_eq_of_ofNonempty_eq {sig : CausalSignature.{u, v}}
    {s t : Set (Assignment sig)} {hs : s.Nonempty} {ht : t.Nonempty}
    {F G : CausalEqns sig} {hFr : F.IsRecursive} {hGr : G.IsRecursive}
    {hFc : ∀ a ∈ s, F.Compatible a} {hGc : ∀ b ∈ t, G.Compatible b}
    (h : CausalTeam.ofNonempty s hs F hFr hFc = CausalTeam.ofNonempty t ht G hGr hGc) : F = G :=
  Option.some.inj (congrArg eqnsOpt h)

private lemma subteam_singleton_eq {sig : CausalSignature.{u, v}}
    {s t : Set (Assignment sig)} {hs : s.Nonempty} {ht : t.Nonempty}
    {H F : CausalEqns sig} {hHr : H.IsRecursive} {hFr : F.IsRecursive}
    {hHc : ∀ x ∈ s, H.Compatible x} {hGc : ∀ x ∈ t, H.Compatible x}
    {a : Assignment sig} {ha : F.Compatible a} (hst : s ⊆ t)
    (heq : CausalTeam.ofNonempty t ht H hHr hGc = CausalTeam.singleton a F hFr ha) :
    CausalTeam.ofNonempty s hs H hHr hHc = CausalTeam.singleton a F hFr ha := by
  obtain rfl : H = F := eqns_eq_of_ofNonempty_eq heq
  have htc := congrArg CausalTeam.teamComp heq
  rw [CausalTeam.teamComp_ofNonempty, CausalTeam.teamComp_singleton] at htc
  have hs_eq : s = {a} := Set.Subset.antisymm (htc ▸ hst) fun x hx ↦ by
    obtain ⟨b, hb⟩ := hs
    have hxa : x = a := Set.mem_singleton_iff.mp hx
    have hba : b = a := Set.mem_singleton_iff.mp ((htc ▸ hst) hb)
    rw [hxa, ← hba]; exact hb
  subst hs_eq; rfl

/-- Causal-team class over `sigBool2` of `.empty` and nonempty `erratum3Eqns` teams. -/
def K_flat_not_union : CTClass sigBool2 :=
  {T | T = .empty ∨ ∃ t hne hrec hcomp, T = .ofNonempty t hne erratum3Eqns hrec hcomp}

/-- `.empty` belongs to `K_flat_not_union`. -/
theorem erratum3_empty_mem_K_flat_not_union : CausalTeam.empty ∈ K_flat_not_union := Or.inl rfl

/-- `K_flat_not_union` is causally downward closed. -/
theorem K_flat_not_union_isDownwardClosed : K_flat_not_union.IsDownwardClosed := by
  rintro (_ | ⟨s, hs, G, hGr, hGc⟩) (_ | ⟨t, ht, F, hFr, hFc⟩) hsub hT
  · exact Or.inl rfl
  · exact Or.inl rfl
  · cases (CausalTeam.subteam_empty_iff.mp hsub)
  · obtain ⟨-, rfl⟩ := CausalTeam.ofNonempty_subteam_ofNonempty_iff.mp hsub
    obtain ⟨_, _, _, _, hEq⟩ := hT.resolve_left fun h ↦ by cases h
    obtain rfl : G = erratum3Eqns := eqns_eq_of_ofNonempty_eq hEq
    exact Or.inr ⟨s, hs, hGr, hGc, rfl⟩

/-- `K_flat_not_union` is flat. -/
theorem K_flat_not_union_isFlat : K_flat_not_union.IsFlat := by
  rintro (_ | ⟨t, hne, G, hGr, hGc⟩)
  · exact ⟨fun _ ↦ trivial, fun _ ↦ Or.inl rfl⟩
  · refine ⟨fun hT s hs ↦ ?_, fun hsing ↦ ?_⟩
    · obtain ⟨_, _, _, _, hEq⟩ := hT.resolve_left fun h ↦ by cases h
      obtain rfl : G = erratum3Eqns := eqns_eq_of_ofNonempty_eq hEq
      exact Or.inr ⟨{s}, Set.singleton_nonempty s, hGr, fun _ hm ↦ hm ▸ hGc s hs, rfl⟩
    · obtain ⟨s₀, hs₀⟩ := hne
      obtain ⟨_, _, _, _, hEq⟩ := (hsing s₀ hs₀).resolve_left fun h ↦ by cases h
      obtain rfl : G = erratum3Eqns := eqns_eq_of_ofNonempty_eq hEq
      exact Or.inr ⟨t, ⟨s₀, hs₀⟩, hGr, hGc, rfl⟩

/-- `K_flat_not_union` fails union closure because `T.union T` strips `conVars`. -/
theorem K_flat_not_union_not_isUnionClosed : ¬ K_flat_not_union.IsUnionClosed := by
  intro hun
  let T : CausalTeam sigBool2 := CausalTeam.singleton erratum3Assign₀ erratum3Eqns
    erratum3Eqns_isRecursive erratum3Eqns_compat_assign₀
  have hT : T ∈ K_flat_not_union :=
    Or.inr ⟨{erratum3Assign₀}, Set.singleton_nonempty _, erratum3Eqns_isRecursive,
      fun _ hm ↦ hm ▸ erratum3Eqns_compat_assign₀, rfl⟩
  have hsim : T.SimilarEqns T := CausalEqns.Similar.refl erratum3Eqns
  rcases hun hT hT hsim with hE | ⟨_, _, _, _, hEq⟩
  · have htc : (T.union T hsim).teamComp = ∅ := hE ▸ CausalTeam.teamComp_empty
    rw [CausalTeam.teamComp_union, CausalTeam.teamComp_singleton, Set.union_self] at htc
    exact Set.singleton_ne_empty erratum3Assign₀ htc
  · have heqF : erratum3Eqns.union erratum3Eqns (CausalEqns.Similar.refl erratum3Eqns) =
        erratum3Eqns := eqns_eq_of_ofNonempty_eq hEq
    have hcon := congrArg CausalEqns.conVars heqF
    rw [CausalEqns.union_conVars] at hcon
    exact Set.notMem_empty true (hcon ▸ erratum3Eqns_true_mem_conVars)

/-- Causal-team class over `sigBool2` of `.empty`, nonempty teams with `conVars = ∅`, and the
singletons of `erratum3Eqns` at `erratum3Assign₀` and `erratum3Assign₁`. -/
noncomputable def K_union_not_flat : CTClass sigBool2 :=
  {T | T = .empty ∨
    ∃ t hne G hrec hcomp, T = .ofNonempty t hne G hrec hcomp ∧ G.conVars = ∅} ∪
  {CausalTeam.singleton erratum3Assign₀ erratum3Eqns
      erratum3Eqns_isRecursive erratum3Eqns_compat_assign₀,
    CausalTeam.singleton erratum3Assign₁ erratum3Eqns
      erratum3Eqns_isRecursive erratum3Eqns_compat_assign₁}

/-- `.empty` belongs to `K_union_not_flat`. -/
theorem erratum3_empty_mem_K_union_not_flat : CausalTeam.empty ∈ K_union_not_flat :=
  Or.inl (Or.inl rfl)

/-- `K_union_not_flat` is causally downward closed. -/
theorem K_union_not_flat_isDownwardClosed : K_union_not_flat.IsDownwardClosed := by
  rintro (_ | ⟨s, hs, H, hHr, hHc⟩) (_ | ⟨t, ht, G, hGr, hGc⟩) hsub hT
  · exact Or.inl (Or.inl rfl)
  · exact Or.inl (Or.inl rfl)
  · cases (CausalTeam.subteam_empty_iff.mp hsub)
  · obtain ⟨hst, rfl⟩ := CausalTeam.ofNonempty_subteam_ofNonempty_iff.mp hsub
    rcases hT with hL | hpair
    · obtain ⟨_, _, _, _, _, hEq, hcon⟩ := hL.resolve_left fun h ↦ by cases h
      obtain rfl := eqns_eq_of_ofNonempty_eq hEq
      exact Or.inl (Or.inr ⟨s, hs, H, hHr, hHc, rfl, hcon⟩)
    · rcases hpair with h0 | h1
      · exact Or.inr (Or.inl (subteam_singleton_eq hst h0))
      · exact Or.inr (Or.inr (Set.mem_singleton_iff.mpr
          (subteam_singleton_eq hst (Set.mem_singleton_iff.mp h1))))

/-- `K_union_not_flat` is closed under causal unions (since `CausalEqns.union_conVars = ∅`). -/
theorem K_union_not_flat_isUnionClosed : K_union_not_flat.IsUnionClosed := by
  rintro (_ | ⟨s, hs, F, hFr, hFc⟩) T hS hT hsim
  · rw [CausalTeam.union_empty_left]; exact hT
  · cases T with
    | empty => rw [CausalTeam.union_empty_right]; exact hS
    | ofNonempty t ht G hGr hGc =>
      exact Or.inl (Or.inr ⟨s ∪ t, hs.mono Set.subset_union_left, F.union G hsim,
        hFr.union, fun _ ha ↦ ha.elim (fun h ↦ CausalEqns.union_compatible_of_left (hFc _ h))
          (fun h ↦ CausalEqns.union_compatible_of_right (hGc _ h)),
        rfl, CausalEqns.union_conVars F G hsim⟩)

/-- `K_union_not_flat` fails flatness at `{erratum3Assign₀, erratum3Assign₁}` with
`erratum3Eqns`. -/
theorem K_union_not_flat_not_isFlat : ¬ K_union_not_flat.IsFlat := by
  intro hflat
  have hcompat : ∀ s ∈ ({erratum3Assign₀, erratum3Assign₁} : Set (Assignment sigBool2)),
      erratum3Eqns.Compatible s := by
    rintro s (rfl | rfl) <;> [exact erratum3Eqns_compat_assign₀; exact erratum3Eqns_compat_assign₁]
  let T₀ : CausalTeam sigBool2 :=
    CausalTeam.ofNonempty {erratum3Assign₀, erratum3Assign₁} (Set.insert_nonempty _ _)
      erratum3Eqns erratum3Eqns_isRecursive hcompat
  have hsing : ∀ (s : Assignment sigBool2)
      (hs : s ∈ ({erratum3Assign₀, erratum3Assign₁} : Set (Assignment sigBool2))),
      CausalTeam.singleton s erratum3Eqns erratum3Eqns_isRecursive (hcompat s hs) ∈
        K_union_not_flat := by
    intro s hs; rcases hs with rfl | rfl <;> [exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)]
  rcases (hflat T₀).mpr hsing with (hE | ⟨_, _, G, _, _, hEq, hcon⟩) | hpair
  · have htc : T₀.teamComp = ∅ := hE ▸ CausalTeam.teamComp_empty
    rw [CausalTeam.teamComp_ofNonempty] at htc
    exact (Set.insert_nonempty erratum3Assign₀ {erratum3Assign₁}).ne_empty htc
  · exact Set.notMem_empty true
      (hcon ▸ (eqns_eq_of_ofNonempty_eq hEq) ▸ erratum3Eqns_true_mem_conVars)
  · have htc_eq {a : Assignment sigBool2} {ha : erratum3Eqns.Compatible a}
        (hEq : T₀ = CausalTeam.singleton a erratum3Eqns erratum3Eqns_isRecursive ha) :
        ({erratum3Assign₀, erratum3Assign₁} : Set (Assignment sigBool2)) = {a} := by
      have htc := congrArg CausalTeam.teamComp hEq
      rw [CausalTeam.teamComp_ofNonempty, CausalTeam.teamComp_singleton] at htc
      exact htc
    rcases hpair with h0 | h1
    · exact erratum3Assign_ne (Set.mem_singleton_iff.mp
        ((htc_eq h0).subset (Set.mem_insert_of_mem _ rfl))).symm
    · exact erratum3Assign_ne (Set.mem_singleton_iff.mp
        ((htc_eq (Set.mem_singleton_iff.mp h1)).subset (Set.mem_insert _ _)))

end Papers.arxiv_2201_08750
