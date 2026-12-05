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
# Expressivity of `CO` over Causal and Generalized Causal Teams (`SECCOEXPR`)

Formalizes Section 4.1 of `BarberoYang.tex` (`arXiv:2201.08750v1`): causal
unions (`union_ct_df`), flatness, `≼` (`fct_preccurlyeq_closure`, `preccurlyeq_prop`), `Θ^{T^-}`
(`LEMCHARSUB`), `TEOCHARCOCT`, and `LEMWOCF` with the repaired `cf`-undefinability proposition.
Errata: (1) L2559 states `∃ V, 2 ≤ |Ran(V)|`, whereas `∃ F G recursive, ¬ F ~ G` requires two
distinct variables with range `≥ 2`; (2) over `CausalTeam` without `IsEquivClosed`, neither
direction of `CTClass.isFlat_iff_of_isEquivClosed` holds (`CausalTeam.union` strips `conVars`).
-/

@[expose] public section

namespace Papers.arxiv_2201_08750

universe u v

section ExpressivityCO
variable {sig : CausalSignature.{u, v}}

/-! ### Causal Unions (`union_ct_df`) -/

/-- Union `H` of two `~`-similar structural equation systems `F` and `G` (`union_ct_df`):
`endo := F.endo \ F.conVars`, `pa V := F.pa V ∩ G.pa V`, and `fn V s := F.fn V s`. -/
noncomputable def CausalEqns.union (F G : CausalEqns sig) (hsim : F.Similar G) :
    CausalEqns sig where
  endo := F.endo \ F.conVars
  pa V := by classical exact if V ∈ F.endo \ F.conVars then F.pa V ∩ G.pa V else ∅
  self_not_mem_pa V h := by classical split_ifs at h <;> [exact F.self_not_mem_pa V h.1; exact h]
  pa_exo V hV := by classical simp [hV]
  fn V s := by classical exact if V ∈ F.endo \ F.conVars then F.fn V s else Classical.arbitrary _
  fn_dep V s t hst := by
    classical split_ifs at hst ⊢ with hV <;> [exact ((CausalEqns.simFun_iff_dummy F G V).mp
      (hsim.2 V hV) s t hst).trans (hsim.2 V hV t).symm; rfl]
  fn_exo V hV s := by classical simp [hV]

@[simp] theorem CausalEqns.union_endo (F G : CausalEqns sig) (hsim : F.Similar G) :
    (F.union G hsim).endo = F.endo \ F.conVars := rfl
@[simp] theorem CausalEqns.union_pa_of_mem {F G : CausalEqns sig} {hsim : F.Similar G}
    {V : sig.Dom} (hV : V ∈ F.endo \ F.conVars) : (F.union G hsim).pa V = F.pa V ∩ G.pa V := by
  classical simp only [union, hV, ↓reduceIte]
@[simp] theorem CausalEqns.union_pa_of_notMem {F G : CausalEqns sig} {hsim : F.Similar G}
    {V : sig.Dom} (hV : V ∉ F.endo \ F.conVars) : (F.union G hsim).pa V = ∅ :=
  (F.union G hsim).pa_exo V hV
@[simp] theorem CausalEqns.union_fn_of_mem {F G : CausalEqns sig} {hsim : F.Similar G}
    {V : sig.Dom} (hV : V ∈ F.endo \ F.conVars) (s : Assignment sig) :
    (F.union G hsim).fn V s = F.fn V s := by classical simp only [union, hV, ↓reduceIte]
@[simp] theorem CausalEqns.union_fn_of_notMem {F G : CausalEqns sig} {hsim : F.Similar G}
    {V : sig.Dom} (hV : V ∉ F.endo \ F.conVars) (s : Assignment sig) :
    (F.union G hsim).fn V s = Classical.arbitrary (sig.Ran V) := (F.union G hsim).fn_exo V hV s
@[simp] theorem CausalEqns.union_conVars (F G : CausalEqns sig) (hsim : F.Similar G) :
    (F.union G hsim).conVars = ∅ := by
  ext V; simp only [mem_conVars_iff, union_endo, Set.mem_empty_iff_false, iff_false, not_and]
  exact fun hV ⟨c, hc⟩ ↦ hV.2 ⟨hV.1, c, fun s ↦ (union_fn_of_mem hV s).symm.trans (hc s)⟩

/-- Symmetry of equation-system union: `F.union G = G.union F`. -/
theorem CausalEqns.union_symm (F G : CausalEqns sig) (hsim : F.Similar G) :
    F.union G hsim = G.union F hsim.symm := by
  ext1; · exact hsim.1
  · funext V; by_cases hV : V ∈ F.endo \ F.conVars <;> simp [hV, hsim.1 ▸ hV, Set.inter_comm]
  · funext V s; by_cases hV : V ∈ F.endo \ F.conVars
    · simp [hV, hsim.1 ▸ hV, hsim.2 V hV s]
    · simp [hV, hsim.1 ▸ hV]

/-- Recursiveness of `F.union G` when `F` is recursive. -/
theorem CausalEqns.IsRecursive.union {F G : CausalEqns sig} {hsim : F.Similar G}
    (hFr : F.IsRecursive) : (F.union G hsim).IsRecursive := hFr.anti fun p V hadj ↦ by
  rw [causalDigraph_adj] at hadj ⊢; by_cases hV : V ∈ F.endo \ F.conVars
  · rw [union_pa_of_mem hV] at hadj; exact hadj.1
  · exact absurd (union_pa_of_notMem hV ▸ hadj) (Set.notMem_empty p)

/-- `F.union G` is `~`-similar to `F` and `G`, and preserves compatible assignments. -/
theorem CausalEqns.union_similar_left (F G : CausalEqns sig) (hsim : F.Similar G) :
    (F.union G hsim).Similar F := ⟨by simp, fun V hV s ↦ by
  rw [union_endo, union_conVars, Set.sdiff_empty] at hV; exact union_fn_of_mem hV s⟩
theorem CausalEqns.union_similar_right (F G : CausalEqns sig) (hsim : F.Similar G) :
    (F.union G hsim).Similar G := (union_similar_left F G hsim).trans hsim
theorem CausalEqns.union_compatible_of_left {F G : CausalEqns sig} {hsim : F.Similar G}
    {s : Assignment sig} (hs : F.Compatible s) : (F.union G hsim).Compatible s := fun V hV ↦ by
  rw [union_endo] at hV; rw [union_fn_of_mem hV]; exact hs V hV.1
theorem CausalEqns.union_compatible_of_right {F G : CausalEqns sig} {hsim : F.Similar G}
    {s : Assignment sig} (hs : G.Compatible s) : (F.union G hsim).Compatible s :=
  union_symm F G hsim ▸ union_compatible_of_left hs

/-- Similarity `S ~ T` of causal teams, allowing union with the empty causal team. -/
def CausalTeam.SimilarEqns (S T : CausalTeam sig) : Prop :=
  match S, T with
  | .empty, _ | _, .empty => True
  | .ofNonempty _ _ F _ _, .ofNonempty _ _ G _ _ => F.Similar G
lemma CausalTeam.similarEqns_def (S T : CausalTeam sig) : S.SimilarEqns T = match S, T with
    | .empty, _ | _, .empty => True
    | .ofNonempty _ _ F _ _, .ofNonempty _ _ G _ _ => F.Similar G := rfl
@[simp] theorem CausalTeam.similarEqns_empty_left (T : CausalTeam sig) :
    (.empty : CausalTeam sig).SimilarEqns T := by cases T <;> trivial
@[simp] theorem CausalTeam.similarEqns_empty_right (S : CausalTeam sig) :
    S.SimilarEqns (.empty : CausalTeam sig) := by cases S <;> trivial
theorem CausalTeam.SimilarEqns.symm {S T : CausalTeam sig} (h : S.SimilarEqns T) :
    T.SimilarEqns S := by cases S <;> cases T <;> first | simp | exact CausalEqns.Similar.symm h

/-- Causal union `S ∪ T` of two `~`-similar causal teams (`union_ct_df`). -/
noncomputable def CausalTeam.union (S T : CausalTeam sig) (hsim : S.SimilarEqns T) :
    CausalTeam sig :=
  match S, T, hsim with
  | .empty, T, _ => T
  | S, .empty, _ => S
  | .ofNonempty s hs F hFr hFc, .ofNonempty t _ G _ hGc, hsim =>
    .ofNonempty (s ∪ t) (hs.mono Set.subset_union_left) (F.union G hsim) hFr.union fun a ha ↦
      ha.elim (fun h ↦ CausalEqns.union_compatible_of_left (hFc a h))
        (fun h ↦ CausalEqns.union_compatible_of_right (hGc a h))
@[simp] theorem CausalTeam.union_empty_left (T : CausalTeam sig)
    (h : CausalTeam.empty.SimilarEqns T) : CausalTeam.empty.union T h = T := by cases T <;> rfl
@[simp] theorem CausalTeam.union_empty_right (S : CausalTeam sig)
    (h : S.SimilarEqns (.empty : CausalTeam sig)) : S.union .empty h = S := by cases S <;> rfl
/-- Symmetry of causal team union: `S ∪ T = T ∪ S`. -/
theorem CausalTeam.union_symm (S T : CausalTeam sig) (hsim : S.SimilarEqns T) :
    S.union T hsim = T.union S hsim.symm := by
  cases S <;> cases T <;> first | simp |
    (simp only [union]; congr 1; exact Set.union_comm _ _; exact CausalEqns.union_symm _ _ hsim)
@[simp] theorem CausalTeam.teamComp_union (S T : CausalTeam sig) (hsim : S.SimilarEqns T) :
    (S.union T hsim).teamComp = S.teamComp ∪ T.teamComp := by cases S <;> cases T <;> simp [union]

/-- Causal team union agrees with generalized union up to `≈`: `(S ∪ T)^g ≈ S^g ∪ T^g`. -/
theorem CausalTeam.union_toGen_equiv (S T : CausalTeam sig) (hsim : S.SimilarEqns T) :
    (S.union T hsim).toGen.Equiv (S.toGen ∪ T.toGen) := by
  cases S with
  | empty => rw [union_empty_left, toGen_empty, Set.empty_union]; exact .refl _
  | ofNonempty s hs F hFr hFc => cases T with
    | empty => rw [union_empty_right, toGen_empty, Set.union_empty]; exact .refl _
    | ofNonempty t ht G hGr hGc =>
      rw [GenCausalTeam.equiv_iff_forall_exists]; refine ⟨fun st hst ↦ ?_, fun st hst ↦ ?_⟩
      · rw [union, mem_toGen_ofNonempty] at hst; exact hst.1.elim
          (fun h ↦ ⟨⟨_, F, hFr, hFc _ h⟩, Or.inl (mem_toGen_ofNonempty.mpr ⟨h, rfl⟩), rfl,
            hst.2 ▸ CausalEqns.union_similar_left F G hsim⟩)
          (fun h ↦ ⟨⟨_, G, hGr, hGc _ h⟩, Or.inr (mem_toGen_ofNonempty.mpr ⟨h, rfl⟩), rfl,
            hst.2 ▸ CausalEqns.union_similar_right F G hsim⟩)
      · rcases hst with h | h <;> rw [mem_toGen_ofNonempty] at h <;> obtain ⟨ha, he⟩ := h
        · exact ⟨⟨_, F.union G hsim, hFr.union, CausalEqns.union_compatible_of_left (hFc _ ha)⟩,
            mem_toGen_ofNonempty.mpr ⟨Or.inl ha, rfl⟩, rfl,
            by rw [he]; exact CausalEqns.union_similar_left F G hsim⟩
        · exact ⟨⟨_, F.union G hsim, hFr.union, CausalEqns.union_compatible_of_right (hGc _ ha)⟩,
            mem_toGen_ofNonempty.mpr ⟨Or.inr ha, rfl⟩, rfl,
            by rw [he]; exact CausalEqns.union_similar_right F G hsim⟩

private theorem CausalTeam.toGen_eq_empty_iff {T : CausalTeam sig} : T.toGen = ∅ ↔ T = .empty := by
  cases T with | empty => simp | ofNonempty _ h F r c => exact ⟨fun e ↦ False.elim
    (Set.notMem_empty (⟨h.some, F, r, c _ h.some_mem⟩ : RecCausalState sig)
      (e ▸ mem_toGen_ofNonempty.mpr ⟨h.some_mem, rfl⟩)), fun e ↦ by cases e⟩

/-! ### Class Properties and Flatness -/

/-- A class of generalized causal teams over `sig`. -/
abbrev GCTClass (sig : CausalSignature.{u, v}) : Type (max u v) := Set (GenCausalTeam sig)

namespace GCTClass
/-- Downward closure of a class `K` of generalized causal teams under subset `⊆`. -/
def IsDownwardClosed (K : GCTClass sig) : Prop := ∀ ⦃S T⦄, S ⊆ T → T ∈ K → S ∈ K
/-- Closure of a class `K` of generalized causal teams under binary union `∪`. -/
def IsUnionClosed (K : GCTClass sig) : Prop := ∀ ⦃S T⦄, S ∈ K → T ∈ K → S ∪ T ∈ K
/-- Flatness of a class `K` of generalized causal teams: `T ∈ K` iff `{st} ∈ K` for all `st ∈ T`. -/
def IsFlat (K : GCTClass sig) : Prop := ∀ T, T ∈ K ↔ ∀ st ∈ T, ({st} : GenCausalTeam sig) ∈ K
/-- Closure of a class `K` of generalized causal teams under causal equivalence `≈`. -/
def IsEquivClosed (K : GCTClass sig) : Prop := ∀ ⦃S T⦄, S ∈ K → S.Equiv T → T ∈ K
/-- Definability of a class `K` of generalized causal teams by a single `FormulaCO` formula. -/
def DefinableByCO (K : GCTClass sig) : Prop := ∃ α : FormulaCO sig, K = {T | α.ModelsGCT T}

private lemma iUnion_finset_mem {K : GCTClass sig} (hem : (∅ : GenCausalTeam sig) ∈ K)
    (hun : K.IsUnionClosed) {ι : Type*} (u : Finset ι) (f : ι → GenCausalTeam sig)
    (hu : ∀ i ∈ u, f i ∈ K) : (⋃ i ∈ u, f i) ∈ K := by
  classical induction u using Finset.induction_on with
  | empty => simpa using hem
  | insert i u _ ih =>
    exact (show (⋃ j ∈ insert i u, f j) = f i ∪ ⋃ j ∈ u, f j by ext; simp) ▸
      hun (hu i (Finset.mem_insert_self i u)) (ih fun j hj ↦ hu j (Finset.mem_insert_of_mem hj))

/-- Over generalized causal teams, `K` is flat iff `∅ ∈ K`, downward closed, and union closed. -/
theorem isFlat_iff (K : GCTClass sig) :
    K.IsFlat ↔ (∅ : GenCausalTeam sig) ∈ K ∧ K.IsDownwardClosed ∧ K.IsUnionClosed :=
  ⟨fun hf ↦ ⟨(hf ∅).mpr fun _ h ↦ h.elim,
      fun _ _ hsub hT ↦ (hf _).mpr fun st hst ↦ (hf _).mp hT st (hsub hst),
      fun _ _ hS hT ↦ (hf _).mpr fun st h ↦ h.elim ((hf _).mp hS st) ((hf _).mp hT st)⟩,
    fun ⟨hem, hdown, hun⟩ T ↦ ⟨fun hT st hst ↦ hdown (Set.singleton_subset_iff.mpr hst) hT,
      fun hsing ↦ by
        classical have hfin : T.Finite := Set.toFinite T
        exact (show (⋃ st ∈ hfin.toFinset, ({st} : GenCausalTeam sig)) = T by ext; simp) ▸
          iUnion_finset_mem hem hun hfin.toFinset (fun st ↦ ({st} : Set _))
            fun st hst ↦ hsing st (hfin.mem_toFinset.mp hst)⟩⟩
end GCTClass

/-- A class of causal teams over `sig`. -/
abbrev CTClass (sig : CausalSignature.{u, v}) : Type (max u v) := Set (CausalTeam sig)

namespace CTClass
/-- Causal downward closure of a class `K` of causal teams under `CausalTeam.Subteam`. -/
def IsDownwardClosed (K : CTClass sig) : Prop := ∀ ⦃S T⦄, S.Subteam T → T ∈ K → S ∈ K
/-- Closure of a class `K` of causal teams under causal union of equation-similar causal teams. -/
def IsUnionClosed (K : CTClass sig) : Prop :=
  ∀ ⦃S T⦄, S ∈ K → T ∈ K → (hsim : S.SimilarEqns T) → S.union T hsim ∈ K
/-- Flatness of a class `K` of causal teams: `T ∈ K` iff every singleton subteam of `T` is in `K`
(and `.empty ∈ K`). -/
def IsFlat (K : CTClass sig) : Prop :=
  ∀ T : CausalTeam sig, T ∈ K ↔ match T with
    | .empty => True
    | .ofNonempty t _ F hrec hcomp =>
      ∀ (s : Assignment sig) (hs : s ∈ t), CausalTeam.singleton s F hrec (hcomp s hs) ∈ K
/-- Closure of a class `K` of causal teams under causal equivalence `≈`. -/
def IsEquivClosed (K : CTClass sig) : Prop := ∀ ⦃S T⦄, S ∈ K → S.Equiv T → T ∈ K
/-- Definability of a class `K` of causal teams by a single `FormulaCO` formula. -/
def DefinableByCO (K : CTClass sig) : Prop := ∃ α : FormulaCO sig, K = {T | α.ModelsCT T}

private lemma exists_union_finset {K : CTClass sig} (hunion : K.IsUnionClosed)
    {G : CausalEqns sig} {ι : Type*} (u : Finset ι) (hu : u.Nonempty) (f : ι → CausalTeam sig)
    (hmem : ∀ i ∈ u, f i ∈ K ∧ ∀ st ∈ (f i).toGen, st.eqns.Similar G) :
    ∃ M ∈ K, M.toGen.Equiv (⋃ i ∈ u, (f i).toGen) := by
  induction hu using Finset.Nonempty.cons_induction with
  | singleton i => exact ⟨f i, (hmem i (Finset.mem_singleton_self i)).1,
      (show (⋃ j ∈ ({i} : Finset ι), (f j).toGen) = (f i).toGen by ext; simp) ▸ .refl _⟩
  | cons i u _ _ ih =>
    obtain ⟨hK, hsim⟩ := hmem i (Finset.mem_cons_self i u)
    obtain ⟨M, hMK, hMeq⟩ := ih fun j hj ↦ hmem j (Finset.mem_cons_of_mem hj)
    have hsimM : (f i).SimilarEqns M := by
      cases hX : f i with | empty => simp | ofNonempty x hx FX hXr hXc => cases M with
        | empty => simp | ofNonempty m hm FM hMr hMc =>
          obtain ⟨rt, hrt, heq⟩ := ((GenCausalTeam.equiv_iff_forall_exists _ _).mp hMeq).1
            ⟨_, FM, hMr, hMc _ hm.some_mem⟩
            (CausalTeam.mem_toGen_ofNonempty.mpr ⟨hm.some_mem, rfl⟩)
          obtain ⟨j, hj, hrtj⟩ : ∃ j ∈ u, rt ∈ (f j).toGen := by simpa using hrt
          exact ((hX ▸ hsim ⟨_, FX, hXr, hXc _ hx.some_mem⟩)
            (CausalTeam.mem_toGen_ofNonempty.mpr ⟨hx.some_mem, rfl⟩)).trans
            (heq.2.trans ((hmem j (Finset.mem_cons_of_mem hj)).2 rt hrtj)).symm
    exact ⟨(f i).union M hsimM, hunion hK hMK hsimM,
      (show (⋃ j ∈ Finset.cons i u ‹_›, (f j).toGen) = (f i).toGen ∪ ⋃ j ∈ u, (f j).toGen by
        ext; simp) ▸ (CausalTeam.union_toGen_equiv (f i) M hsimM).trans
        (GenCausalTeam.Equiv.union (.refl _) hMeq)⟩

/-- Over causal teams closed under `≈`, `K` is flat iff `.empty ∈ K`, `K` is downward closed, and
`K` is closed under causal unions. Without `IsEquivClosed`, neither direction holds in general
because `CausalTeam.union` strips constant endogenous variables `conVars`. -/
theorem isFlat_iff_of_isEquivClosed {K : CTClass sig} (heq : K.IsEquivClosed) :
    K.IsFlat ↔ CausalTeam.empty ∈ K ∧ K.IsDownwardClosed ∧ K.IsUnionClosed := by
  constructor
  · intro hf; refine ⟨(hf .empty).mpr trivial, fun S T hsub hT ↦ ?_, fun S T hS hT hsim ↦ ?_⟩
    · cases S with | empty => exact (hf .empty).mpr trivial | ofNonempty => cases T with
      | empty => exact hsub.elim | ofNonempty =>
        obtain ⟨hsub_t, rfl⟩ := hsub; exact (hf _).mpr fun a ha ↦ (hf _).mp hT a (hsub_t ha)
    · cases S with | empty => simpa using hT | ofNonempty s _ F _ _ => cases T with
      | empty => simpa using hS | ofNonempty t _ G _ _ =>
        exact (hf _).mpr fun a ha ↦ ha.elim
          (fun h ↦ heq ((hf _).mp hS a h) (CausalTeam.equiv_iff_ofNonempty.mpr
            ⟨rfl, (CausalEqns.union_similar_left F G hsim).symm⟩))
          (fun h ↦ heq ((hf _).mp hT a h) (CausalTeam.equiv_iff_ofNonempty.mpr
            ⟨rfl, (CausalEqns.union_similar_right F G hsim).symm⟩))
  · rintro ⟨hempty, hdown, hunion⟩ T; cases T with
    | empty => exact ⟨fun _ ↦ trivial, fun _ ↦ hempty⟩
    | ofNonempty t hne F hrec hcomp =>
      refine ⟨fun hT s hs ↦ hdown (GenCausalTeam.singleton_subteam_iff.mpr
        (CausalTeam.mem_toGen_ofNonempty.mpr ⟨hs, rfl⟩)) hT, fun hsing ↦ ?_⟩
      classical have hfin : t.Finite := Set.toFinite t
      obtain ⟨M, hMK, hMeq⟩ := exists_union_finset hunion hfin.toFinset.attach
        ⟨⟨hne.some, hfin.mem_toFinset.mpr hne.some_mem⟩, Finset.mem_attach _ _⟩
        (fun a ↦ CausalTeam.singleton a.1 F hrec (hcomp a.1 (hfin.mem_toFinset.mp a.2))) (G := F)
        fun ⟨a, ha⟩ _ ↦ ⟨hsing a (hfin.mem_toFinset.mp ha), fun st hst ↦ by
          rw [CausalTeam.toGen_singleton, Set.mem_singleton_iff] at hst; exact hst ▸ .refl F⟩
      have huni : (⋃ a ∈ hfin.toFinset.attach, (CausalTeam.singleton a.1 F hrec
          (hcomp a.1 (hfin.mem_toFinset.mp a.2))).toGen) =
          (CausalTeam.ofNonempty t hne F hrec hcomp).toGen := by
        ext st; simp only [Set.mem_iUnion, exists_prop, Finset.mem_attach, true_and,
          CausalTeam.toGen_singleton, Set.mem_singleton_iff, CausalTeam.mem_toGen_ofNonempty]
        exact ⟨by rintro ⟨⟨_, ha⟩, rfl⟩; exact ⟨hfin.mem_toFinset.mp ha, rfl⟩,
          fun ⟨hst, he⟩ ↦ ⟨⟨st.assign, hfin.mem_toFinset.mpr hst⟩, by cases st; subst he; rfl⟩⟩
      exact heq hMK ((CausalTeam.equiv_def _ _).mpr (huni ▸ hMeq))
end CTClass

/-! ### Subteam-Equivalence Preorder `≼` (`fct_preccurlyeq_closure`, `preccurlyeq_prop`) -/

/-- The preorder `S ≼ T` on generalized causal teams: `∃ R, S ≈ R ∧ R ⊆ T`. -/
def GenCausalTeam.Preceq (S T : GenCausalTeam sig) : Prop := ∃ R, S.Equiv R ∧ R ⊆ T
lemma GenCausalTeam.preceq_def (S T : GenCausalTeam sig) :
    S.Preceq T = ∃ R, S.Equiv R ∧ R ⊆ T := rfl
theorem GenCausalTeam.Preceq.refl (T : GenCausalTeam sig) : T.Preceq T := ⟨T, .refl T, .rfl⟩
@[simp] theorem GenCausalTeam.empty_preceq (T : GenCausalTeam sig) :
    (∅ : GenCausalTeam sig).Preceq T := ⟨∅, .refl ∅, Set.empty_subset T⟩

/-- The preorder `S ≼ T` on causal teams: `∃ R, S ≈ R ∧ R.Subteam T`. -/
def CausalTeam.Preceq (S T : CausalTeam sig) : Prop := ∃ R, S.Equiv R ∧ R.Subteam T
lemma CausalTeam.preceq_def (S T : CausalTeam sig) :
    S.Preceq T = ∃ R, S.Equiv R ∧ R.Subteam T := rfl
theorem CausalTeam.Preceq.refl (T : CausalTeam sig) : T.Preceq T :=
  ⟨T, GenCausalTeam.Equiv.refl T.toGen, Subteam.refl T⟩
@[simp] theorem CausalTeam.empty_preceq (T : CausalTeam sig) :
    (.empty : CausalTeam sig).Preceq T := ⟨.empty, GenCausalTeam.Equiv.refl _, empty_subteam T⟩

/-- Fact `fct_preccurlyeq_closure` for generalized causal teams and causal teams. -/
theorem GCTClass.preceq_closed_iff (K : GCTClass sig) :
    K.IsDownwardClosed ∧ K.IsEquivClosed ↔ ∀ ⦃S T⦄, S.Preceq T → T ∈ K → S ∈ K :=
  ⟨fun ⟨hd, he⟩ _ _ ⟨_, hSR, hRT⟩ hT ↦ he (hd hRT hT) hSR.symm, fun hp ↦
    ⟨fun S _ hs hT ↦ hp ⟨S, .refl S, hs⟩ hT, fun S _ hS he ↦ hp ⟨S, he.symm, Set.Subset.rfl⟩ hS⟩⟩

theorem CTClass.preceq_closed_iff (K : CTClass sig) :
    K.IsDownwardClosed ∧ K.IsEquivClosed ↔ ∀ ⦃S T⦄, S.Preceq T → T ∈ K → S ∈ K :=
  ⟨fun ⟨hd, he⟩ _ _ ⟨_, hSR, hRT⟩ hT ↦ he (hd hRT hT) hSR.symm, fun hp ↦
    ⟨fun S _ hs hT ↦ hp ⟨S, GenCausalTeam.Equiv.refl S.toGen, hs⟩ hT,
      fun S _ hS he ↦ hp ⟨S, he.symm, CausalTeam.Subteam.refl S⟩ hS⟩⟩

/-- Lemma `preccurlyeq_prop` (i): `S ≼ T ↔ ∀ st ∈ S, {st} ≼ T`. -/
theorem GenCausalTeam.preceq_iff_forall_singleton (S T : GenCausalTeam sig) :
    S.Preceq T ↔ ∀ st ∈ S, ({st} : GenCausalTeam sig).Preceq T :=
  ⟨fun ⟨R, hSR, hRT⟩ st hst ↦ let ⟨rt, hrt, heq⟩ := ((equiv_iff_forall_exists S R).mp hSR).1 st hst
    ⟨{rt}, (equiv_singleton_iff st rt).mpr heq, Set.singleton_subset_iff.mpr (hRT hrt)⟩,
   fun h ↦ ⟨{rt ∈ T | ∃ st ∈ S, st.Equiv rt}, (equiv_iff_forall_exists _ _).mpr ⟨fun st hst ↦
    let ⟨_, hR₀, hR₀T⟩ := h st hst
    let ⟨rt, hrt, heq⟩ := ((equiv_iff_forall_exists {st} _).mp hR₀).1 st rfl
    ⟨rt, ⟨hR₀T hrt, st, hst, heq⟩, heq⟩, fun _ ⟨_, st, hst, heq⟩ ↦ ⟨st, hst, heq⟩⟩, fun _ h ↦ h.1⟩⟩

/-- Lemma `preccurlyeq_prop` (ii): if `T = T^F` is uniform and `S ≼ T`, then `S` is uniform and
`S = S^F`. -/
theorem GenCausalTeam.Preceq.slice_eq_of_slice_eq {S T : GenCausalTeam sig} {F : CausalEqns sig}
    (hST : S.Preceq T) (hTF : T.slice F = T) : S.IsUniform ∧ S.slice F = S :=
  let ⟨R, hSR, hRT⟩ := hST
  have hSF : S.slice F = S := by
    ext st; simp only [mem_slice_iff, and_iff_left_iff_imp]; intro hst
    obtain ⟨rt, hrt, heq⟩ := ((equiv_iff_forall_exists S R).mp hSR).1 st hst
    exact heq.2.trans (mem_slice_iff.mp (hTF.symm ▸ hRT hrt)).2
  ⟨hSF ▸ isUniform_slice S F, hSF⟩

/-- Lemma `preccurlyeq_prop` (iii): `S ≼ T → S^F ≼ T^F`. -/
theorem GenCausalTeam.Preceq.slice {S T : GenCausalTeam sig} (hST : S.Preceq T)
    (F : CausalEqns sig) : (S.slice F).Preceq (T.slice F) :=
  let ⟨R, hSR, hRT⟩ := hST; let hSR' := (equiv_iff_forall_exists S R).mp hSR
  ⟨R.slice F, (equiv_iff_forall_exists _ _).mpr ⟨fun st hst ↦
    let ⟨rt, hrt, heq⟩ := hSR'.1 st hst.1; ⟨rt, ⟨hrt, heq.2.symm.trans hst.2⟩, heq⟩,
    fun rt hrt ↦ let ⟨st, hst, heq⟩ := hSR'.2 rt hrt.1; ⟨st, ⟨hst, heq.2.trans hrt.2⟩, heq⟩⟩,
    fun _ hst ↦ ⟨hRT hst.1, hst.2⟩⟩

/-- Lemma `preccurlyeq_prop` (iv): for causal teams `S, T`, `S ≼ T ↔ S^g ≼ T^g`. -/
theorem CausalTeam.preceq_iff_toGen {S T : CausalTeam sig} :
    S.Preceq T ↔ S.toGen.Preceq T.toGen := by
  refine ⟨fun ⟨R, hSR, hRT⟩ ↦ ⟨R.toGen, hSR, GenCausalTeam.toGen_subteam_iff.mpr hRT⟩, ?_⟩
  rintro ⟨R, hSR, hRT⟩; cases T with
  | empty =>
    rw [toGen_empty, Set.subset_empty_iff] at hRT; subst hRT
    rw [GenCausalTeam.equiv_empty_iff, toGen_eq_empty_iff] at hSR; subst hSR; exact empty_preceq _
  | ofNonempty t ht F hFr hFc =>
    have hc : ∀ st ∈ R, st.eqns = F := fun st hst ↦ (hRT hst).2
    exact ⟨GenCausalTeam.toCausal R,
      (equiv_def _ _).symm ▸ (GenCausalTeam.toCausal_of_const hc).symm ▸ hSR,
      GenCausalTeam.toGen_subteam_iff.mp ((GenCausalTeam.toCausal_of_const hc).symm ▸ hRT)⟩

/-- Lemma `preccurlyeq_prop` (v): `∀ i, S_i ≼ T_i` implies `(⋃ i, S_i) ≼ (⋃ i, T_i)`. -/
theorem GenCausalTeam.preceq_iUnion {ι : Sort*} {S T : ι → GenCausalTeam sig}
    (h : ∀ i, (S i).Preceq (T i)) : GenCausalTeam.Preceq (⋃ i, S i) (⋃ i, T i) :=
  ⟨⋃ i, {rt ∈ T i | ∃ st ∈ S i, st.Equiv rt}, (equiv_iff_forall_exists _ _).mpr
    ⟨fun st hst ↦ let ⟨i, hi⟩ := Set.mem_iUnion.mp hst; let ⟨_, hR₀, hR₀T⟩ := h i
      let ⟨rt, hrt, heq⟩ := ((equiv_iff_forall_exists (S i) _).mp hR₀).1 st hi
      ⟨rt, Set.mem_iUnion.mpr ⟨i, hR₀T hrt, st, hi, heq⟩, heq⟩,
    fun _ hrt ↦ let ⟨i, _, st, hst, heq⟩ := Set.mem_iUnion.mp hrt
      ⟨st, Set.mem_iUnion.mpr ⟨i, hst⟩, heq⟩⟩, Set.iUnion_mono fun _ _ hrt ↦ hrt.1⟩

/-- Lemma `preccurlyeq_prop` (vi): if `S ≼ ⋃ i, T_i`, then `S = ⋃ i, S_i` with `S_i ≼ T_i`. -/
theorem GenCausalTeam.exists_iUnion_of_preceq_iUnion {ι : Sort*} {S : GenCausalTeam sig}
    {T : ι → GenCausalTeam sig} (h : S.Preceq (⋃ i, T i)) :
    ∃ S_fam : ι → GenCausalTeam sig, S = (⋃ i, S_fam i) ∧ ∀ i, (S_fam i).Preceq (T i) := by
  obtain ⟨R, hSR, hRT⟩ := h; have hSR' := (equiv_iff_forall_exists S R).mp hSR
  refine ⟨fun i ↦ {st ∈ S | ({st} : GenCausalTeam sig).Preceq (R ∩ T i)}, ?_, fun i ↦ ⟨R ∩ T i,
    (equiv_iff_forall_exists _ _).mpr ⟨fun st ⟨_, _, hR₀, hR₀R⟩ ↦
      let ⟨rt, hrt, heq⟩ := ((equiv_iff_forall_exists {st} _).mp hR₀).1 st rfl
      ⟨rt, hR₀R hrt, heq⟩, fun rt hrt ↦
      let ⟨st, hst, heq⟩ := hSR'.2 rt hrt.1
      ⟨st, ⟨hst, {rt}, (equiv_singleton_iff st rt).mpr heq, Set.singleton_subset_iff.mpr hrt⟩,
        heq⟩⟩, Set.inter_subset_right⟩⟩
  ext st; simp only [Set.mem_iUnion]; refine ⟨fun hst ↦ ?_, fun ⟨_, hst, _⟩ ↦ hst⟩
  obtain ⟨rt, hrt, heq⟩ := hSR'.1 st hst; obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hRT hrt)
  exact ⟨i, hst, {rt}, (equiv_singleton_iff st rt).mpr heq, Set.singleton_subset_iff.mpr ⟨hrt, hi⟩⟩

/-! ### Characteristic Formulas `Θ^{T^-}` (`LEMCHARSUB`, `COROCHARSUB`, `TEOCHARCOCT`) -/

/-- The `CO`-formula `Θ^t` defining the property of having team component included in `t`. -/
noncomputable def thetaFormula (t : Set (Assignment sig)) : FormulaCO sig :=
  FormulaCO.bigOr sig (((allAssignmentsList sig).filter
    fun s ↦ @decide (s ∈ t) (Classical.propDecidable _)).map FormulaCO.eqAssign)
lemma thetaFormula_def (t : Set (Assignment sig)) :
    thetaFormula t = FormulaCO.bigOr sig (((allAssignmentsList sig).filter
      fun s ↦ @decide (s ∈ t) (Classical.propDecidable _)).map FormulaCO.eqAssign) := rfl

@[simp] theorem isCfFree_thetaFormula (t : Set (Assignment sig)) : (thetaFormula t).IsCfFree := by
  rw [thetaFormula_def, FormulaCO.isCfFree_bigOr]; simp only [List.mem_map]
  rintro _ ⟨s, _, rfl⟩; exact FormulaCO.isCfFree_eqAssign s

private theorem mem_filter_allAssignmentsList {t : Set (Assignment sig)} {s : Assignment sig} :
    s ∈ (allAssignmentsList sig).filter (fun a ↦ @decide (a ∈ t) (Classical.propDecidable _)) ↔
      s ∈ t := by simp only [List.mem_filter, mem_allAssignmentsList, true_and, decide_eq_true_eq]

/-- Lemma `LEMCHARSUB_ct` for generalized causal teams and causal teams. -/
theorem modelsGCT_thetaFormula (S : GenCausalTeam sig) (t : Set (Assignment sig)) :
    (thetaFormula t).ModelsGCT S ↔ S.teamComp ⊆ t := by
  rw [thetaFormula_def, FormulaCO.modelsGCT_bigOr_map]
  let l := (allAssignmentsList sig).filter fun s ↦ @decide (s ∈ t) (Classical.propDecidable _)
  refine ⟨fun ⟨U, hU, hm⟩ a ha ↦ ?_, fun hsub ↦ ⟨fun i ↦ {st ∈ S | st.assign = l[i]}, ?_,
    fun i ↦ (FormulaCO.modelsGCT_eqAssign _ l[i]).mpr fun _ hst ↦ hst.2⟩⟩
  · obtain ⟨st, hst, rfl⟩ := GenCausalTeam.mem_teamComp_iff.mp ha
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hU.symm ▸ hst)
    exact ((FormulaCO.modelsGCT_eqAssign (U i) l[i]).mp (hm i) st hi) ▸
      mem_filter_allAssignmentsList.mp (List.getElem_mem i.isLt)
  · ext st; simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨fun ⟨_, h, _⟩ ↦ h, fun hst ↦ ?_⟩
    obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp (mem_filter_allAssignmentsList.mpr
      (hsub (GenCausalTeam.mem_teamComp_iff.mpr ⟨st, hst, rfl⟩)))
    exact ⟨⟨k, hk⟩, hst, heq.symm⟩

theorem modelsCT_thetaFormula (S : CausalTeam sig) (t : Set (Assignment sig)) :
    (thetaFormula t).ModelsCT S ↔ S.teamComp ⊆ t := by
  rw [FormulaCO.modelsCT_iff_modelsGCT_toGen, modelsGCT_thetaFormula, GenCausalTeam.teamComp_toGen]

/-- Lemma `LEMCHARSUB` (i): for uniform `T = T^F`, `S ⊨^g Θ^{T^-} ∧ Φ^F ↔ S ≼ T`. -/
theorem modelsGCT_theta_and_phiEqns {S T : GenCausalTeam sig} {F : CausalEqns sig}
    (hTF : T.slice F = T) :
    ((thetaFormula T.teamComp).and (phiEqns F)).ModelsGCT S ↔ S.Preceq T := by
  rw [FormulaCO.modelsGCT_and, modelsGCT_thetaFormula, modelsGCT_phiEqns]
  refine ⟨fun ⟨hsub, hsim⟩ ↦ ⟨{rt ∈ T | rt.assign ∈ S.teamComp}, ?_, fun _ h ↦ h.1⟩,
    fun ⟨R, hSR, hRT⟩ ↦ ⟨hSR.teamComp_eq ▸ Set.image_mono hRT, fun st hst ↦
      (GenCausalTeam.mem_slice_iff.mp
        ((GenCausalTeam.Preceq.slice_eq_of_slice_eq ⟨R, hSR, hRT⟩ hTF).2 ▸ hst)).2⟩⟩
  have hs {st rt} (hst : st ∈ S) (hrt : rt ∈ T) : st.eqns.Similar rt.eqns :=
    (hsim st hst).trans (GenCausalTeam.mem_slice_iff.mp (hTF.symm ▸ hrt)).2.symm
  exact (GenCausalTeam.equiv_iff_forall_exists _ _).mpr ⟨fun st hst ↦
    let ⟨rt, hrt, heq⟩ := GenCausalTeam.mem_teamComp_iff.mp
      (hsub (GenCausalTeam.mem_teamComp_iff.mpr ⟨st, hst, rfl⟩))
    ⟨rt, ⟨hrt, GenCausalTeam.mem_teamComp_iff.mpr ⟨st, hst, heq.symm⟩⟩, heq.symm, hs hst hrt⟩,
    fun rt ⟨hrt, st, hst, heq⟩ ↦ ⟨st, hst, heq, hs hst hrt⟩⟩

private lemma CausalTeam.toGen_slice_ofNonempty {t : Set (Assignment sig)} {hne : t.Nonempty}
    {F : CausalEqns sig} {hrec : F.IsRecursive} {hcomp : ∀ s ∈ t, F.Compatible s} :
    (CausalTeam.ofNonempty t hne F hrec hcomp).toGen.slice F =
      (CausalTeam.ofNonempty t hne F hrec hcomp).toGen := by
  ext st; simp only [GenCausalTeam.mem_slice_iff, mem_toGen_ofNonempty, and_iff_left_iff_imp]
  rintro ⟨_, hst⟩; exact hst ▸ CausalEqns.Similar.refl F

/-- Lemma `LEMCHARSUB` (ii) in slice-uniform, nonempty, and empty forms. -/
theorem modelsCT_theta_and_phiEqns_of_slice {S T : CausalTeam sig} {F : CausalEqns sig}
    (hTF : T.toGen.slice F = T.toGen) :
    ((thetaFormula T.teamComp).and (phiEqns F)).ModelsCT S ↔ S.Preceq T := by
  rw [FormulaCO.modelsCT_iff_modelsGCT_toGen, ← GenCausalTeam.teamComp_toGen T,
    modelsGCT_theta_and_phiEqns hTF, ← CausalTeam.preceq_iff_toGen]

theorem modelsCT_theta_and_phiEqns (S : CausalTeam sig) {t : Set (Assignment sig)}
    {hne : t.Nonempty} {F : CausalEqns sig} {hrec : F.IsRecursive}
    {hcomp : ∀ s ∈ t, F.Compatible s} : ((thetaFormula t).and (phiEqns F)).ModelsCT S ↔
      S.Preceq (CausalTeam.ofNonempty t hne F hrec hcomp) := by
  simpa using modelsCT_theta_and_phiEqns_of_slice (S := S)
    (T := CausalTeam.ofNonempty t hne F hrec hcomp) CausalTeam.toGen_slice_ofNonempty

theorem modelsCT_theta_and_phiEqns_empty (S : CausalTeam sig) (F : CausalEqns sig) :
    ((thetaFormula (∅ : Set (Assignment sig))).and (phiEqns F)).ModelsCT S ↔
      S.Preceq .empty := by
  simpa using modelsCT_theta_and_phiEqns_of_slice (S := S) (T := .empty) (F := F) (by simp)

/-- The `CO`-formula `⋁_{F ∈ FUN} (Θ^{(T^F)^-} ∧ Φ^F)` characterizing `{S | S ≼ T}`. -/
noncomputable def charSubFormula (T : GenCausalTeam sig) : FormulaCO sig :=
  FormulaCO.bigOr sig
    ((causalEqnsList sig).map fun F ↦ (thetaFormula (T.slice F).teamComp).and (phiEqns F))
lemma charSubFormula_def (T : GenCausalTeam sig) : charSubFormula T = FormulaCO.bigOr sig
    ((causalEqnsList sig).map fun F ↦ (thetaFormula (T.slice F).teamComp).and (phiEqns F)) := rfl

private theorem iUnion_slice_causalEqnsList (T : GenCausalTeam sig) :
    (⋃ i : Fin (causalEqnsList sig).length, T.slice (causalEqnsList sig)[i]) = T := by
  ext st; simp only [Set.mem_iUnion, GenCausalTeam.mem_slice_iff]
  exact ⟨fun ⟨_, h, _⟩ ↦ h, fun hst ↦
    let ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp (mem_causalEqnsList st.eqns)
    ⟨⟨k, hk⟩, hst, heq ▸ CausalEqns.Similar.refl st.eqns⟩⟩

/-- Corollary `COROCHARSUB`: `S ⊨^g ⋁_F (Θ^{(T^F)^-} ∧ Φ^F) ↔ S ≼ T`. -/
theorem modelsGCT_charSubFormula (S T : GenCausalTeam sig) :
    (charSubFormula T).ModelsGCT S ↔ S.Preceq T := by
  rw [charSubFormula_def, FormulaCO.modelsGCT_bigOr_map]
  have hid : ∀ F : CausalEqns sig, (T.slice F).slice F = T.slice F := fun F ↦ by
    ext st; simp only [GenCausalTeam.mem_slice_iff, and_iff_left_iff_imp]; exact And.right
  refine ⟨fun ⟨S_fam, hU, hm⟩ ↦ hU ▸ iUnion_slice_causalEqnsList T ▸ GenCausalTeam.preceq_iUnion
      fun i ↦ (modelsGCT_theta_and_phiEqns (hid (causalEqnsList sig)[i])).mp (hm i), fun hpre ↦ ?_⟩
  obtain ⟨S_fam, hU, hf⟩ := GenCausalTeam.exists_iUnion_of_preceq_iUnion
    (iUnion_slice_causalEqnsList T ▸ hpre)
  exact ⟨S_fam, hU.symm, fun i ↦ (modelsGCT_theta_and_phiEqns (hid _)).mpr (hf i)⟩

/-- Theorem `TEOCHARCOCT` for generalized causal teams. -/
theorem GCTClass.definableByCO_iff (K : GCTClass sig) :
    K.DefinableByCO ↔ K.IsFlat ∧ K.IsEquivClosed := by
  constructor
  · rintro ⟨α, rfl⟩
    exact ⟨fun T ↦ α.modelsGCT_iff_singleton T, fun _ _ hS heq ↦ (α.modelsGCT_equiv heq).mp hS⟩
  · rintro ⟨hflat, heq⟩; obtain ⟨hempty, hdown, hunion⟩ := (isFlat_iff K).mp hflat
    classical have hfin : K.Finite := Set.toFinite K
    have hT : ⋃₀ K ∈ K := (show (⋃ X ∈ hfin.toFinset, X) = ⋃₀ K by ext; simp) ▸
      iUnion_finset_mem hempty hunion hfin.toFinset id fun _ hX ↦ hfin.mem_toFinset.mp hX
    refine ⟨charSubFormula (⋃₀ K), ?_⟩
    ext S; simp only [Set.mem_ofPred_eq, modelsGCT_charSubFormula]
    exact ⟨fun hS ↦ ⟨S, .refl S, Set.subset_sUnion_of_mem hS⟩,
      fun hpre ↦ (preceq_closed_iff K).mp ⟨hdown, heq⟩ hpre hT⟩

private theorem GenCausalTeam.Preceq.trans_equiv {A B C : GenCausalTeam sig}
    (hAB : A.Preceq B) (hBC : B.Equiv C) : A.Preceq C :=
  let ⟨R, hAR, hRB⟩ := hAB
  ⟨{c ∈ C | ∃ r ∈ R, r.Equiv c}, hAR.trans ((equiv_iff_forall_exists _ _).mpr ⟨fun r hr ↦
    let ⟨c, hc, he⟩ := ((equiv_iff_forall_exists B C).mp hBC).1 r (hRB hr)
    ⟨c, ⟨hc, r, hr, he⟩, he⟩, fun _ ⟨_, r, hr, he⟩ ↦ ⟨r, hr, he⟩⟩), fun _ hc ↦ hc.1⟩

/-- Theorem `TEOCHARCOCT` for causal teams. -/
theorem CTClass.definableByCO_iff (K : CTClass sig) :
    K.DefinableByCO ↔ K.IsFlat ∧ K.IsEquivClosed := by
  constructor
  · rintro ⟨α, rfl⟩; refine ⟨fun T ↦ ?_, fun _ _ hS heq ↦ (α.modelsCT_equiv heq).mp hS⟩
    cases T with
    | empty => exact ⟨fun _ ↦ trivial, fun _ ↦ α.modelsCT_empty⟩
    | ofNonempty => exact α.modelsCT_iff_singleton _
  · rintro ⟨hflat, heq⟩
    obtain ⟨hempty, hdown, hunion⟩ := (isFlat_iff_of_isEquivClosed heq).mp hflat
    let T : GenCausalTeam sig := ⋃₀ (CausalTeam.toGen '' K)
    refine ⟨charSubFormula T, ?_⟩
    ext S; simp only [Set.mem_ofPred_eq, FormulaCO.modelsCT_iff_modelsGCT_toGen,
      modelsGCT_charSubFormula]
    refine ⟨fun hS ↦ ⟨S.toGen, .refl _, Set.subset_sUnion_of_mem ⟨S, hS, rfl⟩⟩, fun hpre ↦ ?_⟩
    cases S with | empty => exact hempty | ofNonempty s hs G hGr hGc =>
      let K_G : Set (CausalTeam sig) := {X ∈ K | ∀ st ∈ X.toGen, st.eqns.Similar G}
      classical have hfin : K_G.Finite := Set.toFinite K_G
      obtain ⟨M, hMK, hMeq⟩ := exists_union_finset hunion hfin.toFinset ⟨.empty,
        hfin.mem_toFinset.mpr ⟨hempty, fun _ h ↦ (CausalTeam.toGen_empty ▸ h).elim⟩⟩
        id (G := G) fun X hX ↦ hfin.mem_toFinset.mp hX
      have hslice : T.slice G = ⋃ X ∈ hfin.toFinset, X.toGen := by
        ext rt; simp only [T, K_G, GenCausalTeam.mem_slice_iff, Set.mem_sUnion, Set.mem_image,
          Set.mem_iUnion, exists_prop, hfin.mem_toFinset, Set.mem_sep_iff]
        exact ⟨fun ⟨⟨_, ⟨X, hXK, rfl⟩, hrtX⟩, hrtG⟩ ↦ ⟨X, ⟨hXK, fun st hst ↦
          (GenCausalTeam.isUniform_toGen X st hst rt hrtX).trans hrtG⟩, hrtX⟩,
          fun ⟨X, ⟨hXK, hXG⟩, hrtX⟩ ↦ ⟨⟨X.toGen, ⟨X, hXK, rfl⟩, hrtX⟩, hXG rt hrtX⟩⟩
      exact (preceq_closed_iff K).mp ⟨hdown, heq⟩ (CausalTeam.preceq_iff_toGen.mpr
        ((CausalTeam.toGen_slice_ofNonempty ▸ hpre.slice G).trans_equiv (hslice ▸ hMeq.symm))) hMK

/-! ### `cf`-Free Invariance (`LEMWOCF`) and `cf`-Undefinability -/

private lemma exists_mem_of_teamComp_eq {S T : GenCausalTeam sig}
    (hcomp : S.teamComp = T.teamComp) {st : RecCausalState sig} (hst : st ∈ S) :
    ∃ rt ∈ T, rt.assign = st.assign :=
  GenCausalTeam.mem_teamComp_iff.mp (hcomp ▸ GenCausalTeam.mem_teamComp_iff.mpr ⟨st, hst, rfl⟩)

private theorem or_modelsGCT_iff_teamComp {S T : GenCausalTeam sig}
    (hcomp : S.teamComp = T.teamComp) {m₁ m₂ : GenCausalTeam sig → Prop}
    (ih1 : ∀ {U V}, U.teamComp = V.teamComp → (m₁ U ↔ m₁ V))
    (ih2 : ∀ {U V}, U.teamComp = V.teamComp → (m₂ U ↔ m₂ V)) :
    (∃ S₁ S₂, S₁ ∪ S₂ = S ∧ m₁ S₁ ∧ m₂ S₂) ↔ (∃ T₁ T₂, T₁ ∪ T₂ = T ∧ m₁ T₁ ∧ m₂ T₂) :=
  have hdir {A B : GenCausalTeam sig} (hAB : A.teamComp = B.teamComp) : (∃ A₁ A₂, A₁ ∪ A₂ = A ∧
      m₁ A₁ ∧ m₂ A₂) → ∃ B₁ B₂, B₁ ∪ B₂ = B ∧ m₁ B₁ ∧ m₂ B₂ := fun ⟨A₁, A₂, hAU, h1, h2⟩ ↦
    have hsub {W : GenCausalTeam sig} (hWA : W ⊆ A) :
        W.teamComp = GenCausalTeam.teamComp {st ∈ B | st.assign ∈ W.teamComp} := Set.ext fun a ↦ by
      simp only [GenCausalTeam.mem_teamComp_iff, Set.mem_sep_iff]
      exact ⟨fun ⟨st, hst, hs⟩ ↦ let ⟨rt, hrt, ha⟩ := exists_mem_of_teamComp_eq hAB (hWA hst)
        ⟨rt, ⟨hrt, st, hst, ha.symm⟩, ha.trans hs⟩,
        fun ⟨_, ⟨_, s₀, hs₀, ha⟩, hs⟩ ↦ ⟨s₀, hs₀, ha.trans hs⟩⟩
    ⟨{st ∈ B | st.assign ∈ A₁.teamComp}, {st ∈ B | st.assign ∈ A₂.teamComp}, Set.ext fun rt ↦ by
      simp only [Set.mem_union, Set.mem_sep_iff]
      exact ⟨fun h ↦ h.elim And.left And.left, fun hrt ↦ (GenCausalTeam.teamComp_union A₁ A₂ ▸
        hAU ▸ hAB ▸ GenCausalTeam.mem_teamComp_iff.mpr ⟨rt, hrt, rfl⟩).elim
        (fun h ↦ Or.inl ⟨hrt, h⟩) (fun h ↦ Or.inr ⟨hrt, h⟩)⟩,
      (ih1 (hsub (hAU ▸ Set.subset_union_left))).mp h1,
      (ih2 (hsub (hAU ▸ Set.subset_union_right))).mp h2⟩
  ⟨hdir hcomp, hdir hcomp.symm⟩

private theorem eq_modelsGCT_of_teamComp_eq {S T : GenCausalTeam sig}
    (hcomp : S.teamComp = T.teamComp) (w : sig.Dom) (x : sig.Ran w) :
    (∀ st ∈ S, st.assign w = x) ↔ (∀ st ∈ T, st.assign w = x) :=
  ⟨fun h _ hst ↦ let ⟨rt, hrt, heq⟩ := exists_mem_of_teamComp_eq hcomp.symm hst; heq ▸ h rt hrt,
   fun h _ hst ↦ let ⟨rt, hrt, heq⟩ := exists_mem_of_teamComp_eq hcomp hst; heq ▸ h rt hrt⟩

/-- Lemma `LEMWOCF` for `CO`, `COv`, and `COd` over generalized causal teams. -/
theorem FormulaCO.modelsGCT_eq_of_teamComp_eq_of_isCfFree {α : FormulaCO sig} (hcf : α.IsCfFree)
    {S T : GenCausalTeam sig} (hcomp : S.teamComp = T.teamComp) :
    α.ModelsGCT S ↔ α.ModelsGCT T := by
  induction α generalizing S T with
  | eq w x => exact eq_modelsGCT_of_teamComp_eq hcomp w x
  | neg β ih =>
    have h {U V : GenCausalTeam sig} (hUV : U.teamComp = V.teamComp) (hU : (neg β).ModelsGCT U) :
        (neg β).ModelsGCT V := fun st hst ↦
      let ⟨rt, hrt, heq⟩ := exists_mem_of_teamComp_eq hUV.symm hst
      (ih ((isCfFree_neg β).mp hcf) (by simp [heq])).not.mp (hU rt hrt)
    exact ⟨h hcomp, h hcomp.symm⟩
  | and _ _ ih1 ih2 =>
    have h := (isCfFree_and _ _).mp hcf; simp [modelsGCT_and, ih1 h.1 hcomp, ih2 h.2 hcomp]
  | or _ _ ih1 ih2 =>
    have h := (isCfFree_or _ _).mp hcf; exact or_modelsGCT_iff_teamComp hcomp (ih1 h.1) (ih2 h.2)
  | cf => exact hcf.elim

theorem FormulaCOV.modelsGCT_eq_of_teamComp_eq_of_isCfFree {φ : FormulaCOV sig} (hcf : φ.IsCfFree)
    {S T : GenCausalTeam sig} (hcomp : S.teamComp = T.teamComp) :
    φ.ModelsGCT S ↔ φ.ModelsGCT T := by
  induction φ generalizing S T with
  | eq w x => exact eq_modelsGCT_of_teamComp_eq hcomp w x
  | neg α => exact show (FormulaCO.neg α).ModelsGCT S ↔ (FormulaCO.neg α).ModelsGCT T from
    FormulaCO.modelsGCT_eq_of_teamComp_eq_of_isCfFree ((FormulaCO.isCfFree_neg α).mpr hcf) hcomp
  | and _ _ ih1 ih2 =>
    have h := (isCfFree_and _ _).mp hcf; simp [modelsGCT_and, ih1 h.1 hcomp, ih2 h.2 hcomp]
  | or _ _ ih1 ih2 =>
    have h := (isCfFree_or _ _).mp hcf; exact or_modelsGCT_iff_teamComp hcomp (ih1 h.1) (ih2 h.2)
  | vvee _ _ ih1 ih2 =>
    have h := (isCfFree_vvee _ _).mp hcf; simp [modelsGCT_vvee, ih1 h.1 hcomp, ih2 h.2 hcomp]
  | cf => exact hcf.elim

theorem FormulaCOD.modelsGCT_eq_of_teamComp_eq_of_isCfFree {φ : FormulaCOD sig} (hcf : φ.IsCfFree)
    {S T : GenCausalTeam sig} (hcomp : S.teamComp = T.teamComp) :
    φ.ModelsGCT S ↔ φ.ModelsGCT T := by
  induction φ generalizing S T with
  | eq w x => exact eq_modelsGCT_of_teamComp_eq hcomp w x
  | dep xs y =>
    have hmem {U V : GenCausalTeam sig} (hUV : U.teamComp = V.teamComp)
        (h : (FormulaCOD.dep xs y).ModelsGCT U) : (FormulaCOD.dep xs y).ModelsGCT V := by
      rw [modelsGCT_dep] at h ⊢; intro st₁ hst₁ st₂ hst₂ hag
      obtain ⟨rt₁, hrt₁, e₁⟩ := exists_mem_of_teamComp_eq hUV.symm hst₁
      obtain ⟨rt₂, hrt₂, e₂⟩ := exists_mem_of_teamComp_eq hUV.symm hst₂
      exact e₁ ▸ e₂ ▸ h rt₁ hrt₁ rt₂ hrt₂ fun w hw ↦ e₁.symm ▸ e₂.symm ▸ hag w hw
    exact ⟨hmem hcomp, hmem hcomp.symm⟩
  | neg α => exact show (FormulaCO.neg α).ModelsGCT S ↔ (FormulaCO.neg α).ModelsGCT T from
    FormulaCO.modelsGCT_eq_of_teamComp_eq_of_isCfFree ((FormulaCO.isCfFree_neg α).mpr hcf) hcomp
  | and _ _ ih1 ih2 =>
    have h := (isCfFree_and _ _).mp hcf; simp [modelsGCT_and, ih1 h.1 hcomp, ih2 h.2 hcomp]
  | or _ _ ih1 ih2 =>
    have h := (isCfFree_or _ _).mp hcf; exact or_modelsGCT_iff_teamComp hcomp (ih1 h.1) (ih2 h.2)
  | cf => exact hcf.elim

/-- Lemma `LEMWOCF` for `CO`, `COv`, and `COd` over causal teams. -/
theorem FormulaCO.modelsCT_eq_of_teamComp_eq_of_isCfFree {α : FormulaCO sig} (hcf : α.IsCfFree)
    {S T : CausalTeam sig} (hcomp : S.teamComp = T.teamComp) : α.ModelsCT S ↔ α.ModelsCT T := by
  simpa [modelsCT_iff_modelsGCT_toGen] using modelsGCT_eq_of_teamComp_eq_of_isCfFree hcf (by simpa)
theorem FormulaCOV.modelsCT_eq_of_teamComp_eq_of_isCfFree {φ : FormulaCOV sig} (hcf : φ.IsCfFree)
    {S T : CausalTeam sig} (hcomp : S.teamComp = T.teamComp) : φ.ModelsCT S ↔ φ.ModelsCT T := by
  simpa [modelsCT_iff_modelsGCT_toGen] using modelsGCT_eq_of_teamComp_eq_of_isCfFree hcf (by simpa)
theorem FormulaCOD.modelsCT_eq_of_teamComp_eq_of_isCfFree {φ : FormulaCOD sig} (hcf : φ.IsCfFree)
    {S T : CausalTeam sig} (hcomp : S.teamComp = T.teamComp) : φ.ModelsCT S ↔ φ.ModelsCT T := by
  simpa [modelsCT_iff_modelsGCT_toGen] using modelsGCT_eq_of_teamComp_eq_of_isCfFree hcf (by simpa)

private theorem exists_not_similar_witness (sig : CausalSignature.{u, v})
    (h2 : ∃ u v : sig.Dom, u ≠ v ∧ 2 ≤ Fintype.card (sig.Ran u) ∧ 2 ≤ Fintype.card (sig.Ran v)) :
    ∃ (F G : CausalEqns sig) (_ : F.IsRecursive) (_ : G.IsRecursive) (s : Assignment sig),
      ¬ F.Similar G ∧ F.Compatible s ∧ G.Compatible s := by
  obtain ⟨u, v, huv, hu2, hv2⟩ := h2
  obtain ⟨a₁, a₂, ha⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card (sig.Ran u))
  obtain ⟨b₁, b₂, hb⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card (sig.Ran v))
  let G : CausalEqns sig := ⟨∅, fun _ ↦ ∅, fun w ↦ Set.notMem_empty w, fun _ _ ↦ rfl,
    fun w _ ↦ Classical.arbitrary _, fun _ _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
  have hG_rec : G.IsRecursive := by
    rw [CausalEqns.isRecursive_iff]; intro w hc; cases hc <;> exact Set.notMem_empty w ‹_›
  let F : CausalEqns sig :=
    { endo := {v}, pa w := by classical exact if w = v then {u} else ∅
      self_not_mem_pa w h := by classical by_cases hw : w = v <;> simp [hw, huv.symm] at h
      pa_exo w hw := by classical simp [show w ≠ v from hw]
      fn w s := by classical exact if h : w = v then
        h ▸ (if s u = a₁ then b₁ else b₂) else Classical.arbitrary _
      fn_dep w s t hst := by
        classical by_cases h : w = v <;> [subst h; simp [h]]; simp [hst u (by simp)]
      fn_exo w hw _ := by classical simp [show w ≠ v from hw] }
  have hF_rec : F.IsRecursive := by
    have hadj {x y} (h : F.causalDigraph.Adj x y) : x = u ∧ y = v := by
      rw [CausalEqns.causalDigraph_adj] at h; dsimp only [F] at h; by_cases hy : y = v <;> simp_all
    have htran {x y} (h : Relation.TransGen F.causalDigraph.Adj x y) : x = u ∧ y = v :=
      Relation.TransGen.rec (motive := fun {z} _ ↦ x = u ∧ z = v) hadj
        (fun _ h' ih ↦ absurd (hadj h').1 (ih.2 ▸ huv.symm)) h
    rw [CausalEqns.isRecursive_iff]; intro w hc; exact huv ((htran hc).1.symm.trans (htran hc).2)
  have hnsim : ¬ F.Similar G := fun hsim ↦ Set.notMem_empty v (hsim.1 ▸ (show v ∈ F.endo \ F.conVars
    from ⟨rfl, fun ⟨_, c, hc⟩ ↦
      let s (x : sig.Ran u) : Assignment sig := fun w ↦ by
        classical exact if h : w = u then h ▸ x else Classical.arbitrary _
      hb (((by classical simp [F, s] : F.fn v (s a₁) = b₁).symm.trans (hc (s a₁))).trans
        ((hc (s a₂)).symm.trans (by classical simp [F, s, ha.symm] : F.fn v (s a₂) = b₂)))⟩)).1
  obtain ⟨s, hFc⟩ := hF_rec.exists_compatible
  exact ⟨F, G, hF_rec, hG_rec, s, hnsim, hFc, fun w hw ↦ (Set.notMem_empty w hw).elim⟩

/-- Sharp characterization of when non-`~`-similar recursive equation systems exist:
iff at least two distinct variables have range cardinality `≥ 2`. -/
theorem exists_not_similar_iff_two_vars_ge_two (sig : CausalSignature.{u, v}) :
    (∃ F G : CausalEqns sig, F.IsRecursive ∧ G.IsRecursive ∧ ¬ F.Similar G) ↔
      ∃ u v : sig.Dom, u ≠ v ∧ 2 ≤ Fintype.card (sig.Ran u) ∧ 2 ≤ Fintype.card (sig.Ran v) := by
  constructor
  · rintro ⟨F, G, -, -, hnsim⟩; by_contra hnot
    have hall (H : CausalEqns sig) : H.endo \ H.conVars = ∅ := Set.eq_empty_of_forall_notMem
      fun w ⟨hw, hnc⟩ ↦ hnc ⟨hw, H.fn w (fun _ ↦ Classical.arbitrary _), fun s ↦ by
        by_cases hw1 : Fintype.card (sig.Ran w) ≤ 1
        · exact (Fintype.card_le_one_iff_subsingleton.mp hw1).elim _ _
        · refine H.fn_dep w s _ fun p hp ↦ (Fintype.card_le_one_iff_subsingleton.mp ?_).elim _ _
          by_contra hgt
          exact hnot ⟨w, p, fun h ↦ H.self_not_mem_pa w (h.symm ▸ hp), by omega, by omega⟩⟩
    exact hnsim ⟨(hall F).trans (hall G).symm, fun w hw ↦ by simp [hall F] at hw⟩
  · intro h2; obtain ⟨F, G, hFr, hGr, _, hnsim, _⟩ := exists_not_similar_witness sig h2
    exact ⟨F, G, hFr, hGr, hnsim⟩

private lemma ne_setOf_of_iff {α : Type*} (P : α → Prop) {Q : α → Prop} {x y : α}
    (hx : P x) (hy : ¬ P y) (hxy : Q x ↔ Q y) : {z | P z} ≠ {z | Q z} :=
  fun h ↦ hy ((Set.ext_iff.mp h y).mpr (hxy.mp ((Set.ext_iff.mp h x).mp hx)))

private theorem exists_undefinable_witness_formula {sig : CausalSignature.{u, v}}
    (h2 : ∃ u v : sig.Dom, u ≠ v ∧ 2 ≤ Fintype.card (sig.Ran u) ∧ 2 ≤ Fintype.card (sig.Ran v)) :
    ∃ (α : FormulaCO sig) (stF stG : RecCausalState sig),
      stF.assign = stG.assign ∧ α.ModelsGCT {stF} ∧ ¬ α.ModelsGCT {stG} := by
  obtain ⟨F, G, hFr, hGr, s, hnsim, hFc, hGc⟩ := exists_not_similar_witness sig h2
  refine ⟨(thetaFormula {s}).and (phiEqns F), ⟨s, F, hFr, hFc⟩, ⟨s, G, hGr, hGc⟩, rfl, ?_, ?_⟩
  · exact (FormulaCO.modelsGCT_and _ _ _).mpr ⟨(modelsGCT_thetaFormula _ _).mpr (by simp),
      (modelsGCT_phiEqns _ _).mpr fun _ h ↦ h ▸ .refl F⟩
  · exact fun h ↦ hnsim ((modelsGCT_phiEqns _ _).mp
      ((FormulaCO.modelsGCT_and _ _ _).mp h).2 ⟨s, G, hGr, hGc⟩ rfl).symm

/-- Repaired `cf`-undefinability proposition over generalized causal teams: when at least two
distinct variables have range size `≥ 2`, there is a `CO`-definable class not definable by any
`cf`-free formula of `CO`, `COv`, or `COd`. (Erratum: L2559 states only `∃ V, 2 ≤ |Ran(V)|`.) -/
theorem undefinable_without_cf_GCT {sig : CausalSignature.{u, v}}
    (h2 : ∃ u v : sig.Dom, u ≠ v ∧ 2 ≤ Fintype.card (sig.Ran u) ∧ 2 ≤ Fintype.card (sig.Ran v)) :
    ∃ K : GCTClass sig, K.DefinableByCO ∧
      (∀ θ : FormulaCO sig, θ.IsCfFree → K ≠ {T : GenCausalTeam sig | θ.ModelsGCT T}) ∧
      (∀ φ : FormulaCOV sig, φ.IsCfFree → K ≠ {T : GenCausalTeam sig | φ.ModelsGCT T}) ∧
      (∀ ψ : FormulaCOD sig, ψ.IsCfFree → K ≠ {T : GenCausalTeam sig | ψ.ModelsGCT T}) := by
  obtain ⟨α, stF, stG, heq, hF_in, hG_notin⟩ := exists_undefinable_witness_formula h2
  have hcomp : GenCausalTeam.teamComp {stF} = GenCausalTeam.teamComp {stG} := by simp [heq]
  have hne {m} := ne_setOf_of_iff (fun T ↦ α.ModelsGCT T) hF_in hG_notin (Q := m)
  exact ⟨{T | α.ModelsGCT T}, ⟨α, rfl⟩,
    fun _ hcf ↦ hne (FormulaCO.modelsGCT_eq_of_teamComp_eq_of_isCfFree hcf hcomp),
    fun _ hcf ↦ hne (FormulaCOV.modelsGCT_eq_of_teamComp_eq_of_isCfFree hcf hcomp),
    fun _ hcf ↦ hne (FormulaCOD.modelsGCT_eq_of_teamComp_eq_of_isCfFree hcf hcomp)⟩

/-- Repaired `cf`-undefinability proposition over causal teams under the sharp two-variable range
bound. -/
theorem undefinable_without_cf_CT {sig : CausalSignature.{u, v}}
    (h2 : ∃ u v : sig.Dom, u ≠ v ∧ 2 ≤ Fintype.card (sig.Ran u) ∧ 2 ≤ Fintype.card (sig.Ran v)) :
    ∃ K : CTClass sig, K.DefinableByCO ∧
      (∀ θ : FormulaCO sig, θ.IsCfFree → K ≠ {T : CausalTeam sig | θ.ModelsCT T}) ∧
      (∀ φ : FormulaCOV sig, φ.IsCfFree → K ≠ {T : CausalTeam sig | φ.ModelsCT T}) ∧
      (∀ ψ : FormulaCOD sig, ψ.IsCfFree → K ≠ {T : CausalTeam sig | ψ.ModelsCT T}) := by
  obtain ⟨α, stF, stG, heq, hF_in, hG_notin⟩ := exists_undefinable_witness_formula h2
  let TF := CausalTeam.singleton stF.assign stF.eqns stF.isRec stF.compat
  let TG := CausalTeam.singleton stG.assign stG.eqns stG.isRec stG.compat
  have hF_ct : α.ModelsCT TF := by
    simpa [TF, FormulaCO.modelsCT_iff_modelsGCT_toGen] using hF_in
  have hG_ct : ¬ α.ModelsCT TG := by
    simpa [TG, FormulaCO.modelsCT_iff_modelsGCT_toGen] using hG_notin
  have hcomp : TF.teamComp = TG.teamComp := by simp [TF, TG, heq]
  have hne {m} := ne_setOf_of_iff (fun T ↦ α.ModelsCT T) hF_ct hG_ct (Q := m)
  exact ⟨{T | α.ModelsCT T}, ⟨α, rfl⟩,
    fun _ hcf ↦ hne (FormulaCO.modelsCT_eq_of_teamComp_eq_of_isCfFree hcf hcomp),
    fun _ hcf ↦ hne (FormulaCOV.modelsCT_eq_of_teamComp_eq_of_isCfFree hcf hcomp),
    fun _ hcf ↦ hne (FormulaCOD.modelsCT_eq_of_teamComp_eq_of_isCfFree hcf hcomp)⟩

end ExpressivityCO

end Papers.arxiv_2201_08750
