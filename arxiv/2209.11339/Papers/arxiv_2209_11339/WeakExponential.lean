module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter F. Faul, Graham Manuell, "Machine
   Space I: Weak exponentials and quantification over compact spaces", arXiv:2209.11339,
   https://arxiv.org/abs/2209.11339, DOI: https://doi.org/10.46298/lmcs-22(2:2)2026. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_11339.Defs

/-!
# Weak Exponentials, Quotient Sections, Triquotients, and Semi-Open Quotients

Formalizes Sections 3.1 and 3.2.2 of Faul and Manuell's *Machine Space I: Weak exponentials and
quantification over compact spaces* (`arXiv:2209.11339`) under standard Lean axioms:

1. **Universal property of $\Sigma^{\Sigma^G}$**: `expTransposeHom` and `expAdjunctionEquiv`
   establishing the exponential adjunction
   $\mathrm{Frm}(\mathcal{O}(\Sigma^{\Sigma^G}), M) \simeq M \oplus \mathcal{O}(\Sigma^G)$.
2. **Weak exponential property**: `weakExponential_lift`, showing that machine space
   $\Sigma^{\Sigma^G}$ equipped with $\widetilde{\mathrm{ev}}$ is a weak exponential with base
   $\Sigma$ and exponent $X = \langle G \mid R \rangle$.
3. **Point-free quotient map and continuous section**: `pointfreeQuotStar`, `locCptEvalOpen`, and
   `exists_pointfreeSection`, constructing a frame homomorphism section $s^*$ of $q^*$ preserving
   the evaluation open whenever $\mathcal{O}X = \langle G \mid R \rangle$ is continuous (locally
   compact).
4. **Triquotients and semi-open quotients**: `IsTriquotient`, `IsTriquotient.retract_of_surjective`,
   `triquotient_reconstructs_eval`, `IsSemiOpenQuotient`, and
   `isContinuousPreorder_of_semiOpenQuotient_machineSpace`, proving that any semi-open quotient
   from machine space onto $\mathcal{O}X$ (with the Scott topology) forces $\mathcal{O}X$ to be
   continuous.

## Main declarations

- `Papers.arxiv_2209_11339.expTransposeHom`,
  `Papers.arxiv_2209_11339.expTransposeHom_boxOpen_finset`,
  `Papers.arxiv_2209_11339.freeFrameCoprodMapInl_expTransposeHom_evalOpen`,
  `Papers.arxiv_2209_11339.expAdjunctionEquiv`: exponential transpose and adjunction for
  $\Sigma^{\Sigma^G}$.
- `Papers.arxiv_2209_11339.weakExponential_lift`: weak exponential lifting property of
  $(\Sigma^{\Sigma^G}, \widetilde{\mathrm{ev}})$.
- `Papers.arxiv_2209_11339.pointfreeQuotMap`, `Papers.arxiv_2209_11339.pointfreeQuotStar`,
  `Papers.arxiv_2209_11339.locCptEvalOpen`,
  `Papers.arxiv_2209_11339.coprodPresentationMapInl_pointfreeQuotStar_locCptEvalOpen`,
  `Papers.arxiv_2209_11339.exists_pointfreeSection`: point-free quotient map $q^*$, locally
  compact evaluation open, and continuous section $s^*$.
- `Papers.arxiv_2209_11339.IsTriquotient`,
  `Papers.arxiv_2209_11339.IsTriquotient.retract_of_surjective`,
  `Papers.arxiv_2209_11339.triquotient_reconstructs_eval`,
  `Papers.arxiv_2209_11339.IsSemiOpenQuotient`,
  `Papers.arxiv_2209_11339.isContinuousPreorder_of_semiOpenQuotient_machineSpace`: triquotient
  evaluation reconstruction and continuity from semi-open quotients of machine space.

## Source correspondence

- `main.tex` (`arXiv:2209.11339`):
  - Section 3.1, `\label{prop:weak_exponential}` (lines 330–357): `expTransposeHom`,
    `expTransposeHom_boxOpen_finset`, `freeFrameCoprodMapInl_expTransposeHom_evalOpen`,
    `expAdjunctionEquiv`, `weakExponential_lift`.
  - Section 3.2, `\label{def:quotient}` (lines 368–385): `pointfreeQuotMap`, `pointfreeQuotStar`,
    `locCptEvalOpen`, `coprodPresentationMapInl_pointfreeQuotStar_locCptEvalOpen`.
  - Section 3.2, `\label{prop:section_from_exponential_to_machine_space}` (lines 391–417):
    `exists_pointfreeSection`.
  - Section 3.2.2 (lines 521–575): `IsTriquotient`, `IsTriquotient.retract_of_surjective`,
    `triquotient_reconstructs_eval`, `IsSemiOpenQuotient`,
    `isContinuousPreorder_of_semiOpenQuotient_machineSpace`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_11339

open Order Topology TopologicalSpace

universe u v w

/-! ### Universal property of $\Sigma^{\Sigma^G}$ -/

private lemma finsetCompact_empty_eq {G : Type u} :
    Order.FreeFrame.finsetCompact (∅ : Finset (Finset G)) = ⊥ := by
  ext F
  simp

private lemma finsetCompact_singleton_eq {G : Type u} (F : Finset G) :
    Order.FreeFrame.finsetCompact ({F} : Finset (Finset G)) = Order.FreeFrame.principal F := by
  ext F'
  simp

private lemma finsetCompact_union_eq {G : Type u} [DecidableEq G]
    (S₁ S₂ : Finset (Finset G)) :
    Order.FreeFrame.finsetCompact (S₁ ∪ S₂) =
      Order.FreeFrame.finsetCompact S₁ ⊔ Order.FreeFrame.finsetCompact S₂ := by
  ext F'
  simp only [Order.FreeFrame.mem_finsetCompact_iff, Finset.mem_union, Order.FreeFrame.mem_sup]
  exact ⟨fun ⟨F, hF, hsub⟩ ↦ hF.elim (fun h ↦ Or.inl ⟨F, h, hsub⟩) (fun h ↦ Or.inr ⟨F, h, hsub⟩),
    fun h ↦ h.elim (fun ⟨F, h, hsub⟩ ↦ ⟨F, Or.inl h, hsub⟩)
      (fun ⟨F, h, hsub⟩ ↦ ⟨F, Or.inr h, hsub⟩)⟩

private lemma finsetCompact_le_iff {G : Type u} (S : Finset (Finset G)) (U : Order.FreeFrame G) :
    Order.FreeFrame.finsetCompact S ≤ U ↔ ∀ F ∈ S, F ∈ U := by
  refine ⟨fun h F hFS ↦ ?_, fun h F' hF' ↦ ?_⟩
  · have hmem : F ∈ Order.FreeFrame.finsetCompact S :=
      (Order.FreeFrame.mem_finsetCompact_iff S F).mpr ⟨F, hFS, Finset.Subset.refl F⟩
    exact h hmem
  · obtain ⟨F, hFS, hsub⟩ := (Order.FreeFrame.mem_finsetCompact_iff S F').mp hF'
    exact U.mem_of_subset (h F hFS) hsub

/-- Exponential transpose sending `u' : Order.FreeFrameCoprod M G` to the frame homomorphism
`FrameHom (MachineSpaceOpens G) M` given by
`V ↦ ⨆ (S : Finset (Finset G)) (_ : toScott (finsetCompact S) ∈ V), S.inf u'`. -/
def expTransposeHom {G : Type u} {M : Type v} [Order.Frame M]
    (u' : Order.FreeFrameCoprod M G) : FrameHom (MachineSpaceOpens G) M where
  toFun V :=
    ⨆ (S : Finset (Finset G))
      (_ : Topology.WithScott.toScott (Order.FreeFrame.finsetCompact S) ∈ V), S.inf u'
  map_inf' V₁ V₂ := by
    classical
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun S hS ↦ ?_
      rw [Opens.mem_inf] at hS
      exact le_inf
        (le_iSup₂ (f := fun S' (_ : Topology.WithScott.toScott
          (Order.FreeFrame.finsetCompact S') ∈ V₁) ↦ S'.inf u') S hS.1)
        (le_iSup₂ (f := fun S' (_ : Topology.WithScott.toScott
          (Order.FreeFrame.finsetCompact S') ∈ V₂) ↦ S'.inf u') S hS.2)
    · rw [iSup₂_inf_eq]
      refine iSup₂_le fun S₁ hS₁ ↦ ?_
      rw [inf_iSup₂_eq]
      refine iSup₂_le fun S₂ hS₂ ↦ ?_
      have hup₁ : IsUpperSet (V₁ : Set (MachineSpacePt G)) :=
        Topology.IsScott.isUpperSet_of_isOpen (D := Set.univ) V₁.isOpen
      have hup₂ : IsUpperSet (V₂ : Set (MachineSpacePt G)) :=
        Topology.IsScott.isUpperSet_of_isOpen (D := Set.univ) V₂.isOpen
      have hle₁ : Topology.WithScott.toScott (Order.FreeFrame.finsetCompact S₁) ≤
          Topology.WithScott.toScott (Order.FreeFrame.finsetCompact (S₁ ∪ S₂)) := by
        change Order.FreeFrame.finsetCompact S₁ ≤ Order.FreeFrame.finsetCompact (S₁ ∪ S₂)
        rw [finsetCompact_union_eq]
        exact le_sup_left
      have hle₂ : Topology.WithScott.toScott (Order.FreeFrame.finsetCompact S₂) ≤
          Topology.WithScott.toScott (Order.FreeFrame.finsetCompact (S₁ ∪ S₂)) := by
        change Order.FreeFrame.finsetCompact S₂ ≤ Order.FreeFrame.finsetCompact (S₁ ∪ S₂)
        rw [finsetCompact_union_eq]
        exact le_sup_right
      have hmem : Topology.WithScott.toScott (Order.FreeFrame.finsetCompact (S₁ ∪ S₂)) ∈
          V₁ ⊓ V₂ :=
        ⟨hup₁ hle₁ hS₁, hup₂ hle₂ hS₂⟩
      rw [← Finset.inf_union]
      exact le_iSup₂ (f := fun S (_ : Topology.WithScott.toScott
        (Order.FreeFrame.finsetCompact S) ∈ V₁ ⊓ V₂) ↦ S.inf u') (S₁ ∪ S₂) hmem
  map_top' := by
    refine top_unique ?_
    have h0 : (∅ : Finset (Finset G)).inf u' = ⊤ := Finset.inf_empty
    exact h0 ▸ le_iSup₂ (f := fun S (_ : Topology.WithScott.toScott
      (Order.FreeFrame.finsetCompact S) ∈ (⊤ : MachineSpaceOpens G)) ↦ S.inf u')
      (∅ : Finset (Finset G)) (Opens.mem_top _)
  map_sSup' 𝒱 := by
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun S hS ↦ ?_
      rw [Opens.mem_sSup] at hS
      obtain ⟨V, hV𝒱, hSV⟩ := hS
      exact (le_iSup₂ (f := fun S' (_ : Topology.WithScott.toScott
        (Order.FreeFrame.finsetCompact S') ∈ V) ↦ S'.inf u') S hSV).trans
        (le_sSup ⟨V, hV𝒱, rfl⟩)
    · refine sSup_le ?_
      rintro _ ⟨V, hV𝒱, rfl⟩
      refine iSup₂_le fun S hSV ↦ ?_
      have hSsup : Topology.WithScott.toScott (Order.FreeFrame.finsetCompact S) ∈ sSup 𝒱 :=
        Opens.mem_sSup.mpr ⟨V, hV𝒱, hSV⟩
      exact le_iSup₂ (f := fun S' (_ : Topology.WithScott.toScott
        (Order.FreeFrame.finsetCompact S') ∈ sSup 𝒱) ↦ S'.inf u') S hSsup

/-- Unfolding equation for `expTransposeHom`. -/
theorem expTransposeHom_def {G : Type u} {M : Type v} [Order.Frame M]
    (u' : Order.FreeFrameCoprod M G) :
    ⇑(expTransposeHom u') = fun V : MachineSpaceOpens G ↦
      ⨆ (S : Finset (Finset G))
        (_ : Topology.WithScott.toScott (Order.FreeFrame.finsetCompact S) ∈ V), S.inf u' := by
  dsimp [expTransposeHom]

/-- Pointwise evaluation formula for `expTransposeHom`. -/
@[simp, grind =] theorem expTransposeHom_apply {G : Type u} {M : Type v} [Order.Frame M]
    (u' : Order.FreeFrameCoprod M G) (V : MachineSpaceOpens G) :
    expTransposeHom u' V =
      ⨆ (S : Finset (Finset G))
        (_ : Topology.WithScott.toScott (Order.FreeFrame.finsetCompact S) ∈ V), S.inf u' := by
  dsimp [expTransposeHom]

/-- `expTransposeHom u'` evaluates on a finite basic box open `boxOpen (F : Set G)` to `u' F`. -/
theorem expTransposeHom_boxOpen_finset {G : Type u} {M : Type v} [Order.Frame M]
    (u' : Order.FreeFrameCoprod M G) (F : Finset G) :
    expTransposeHom u' (boxOpen (F : Set G)) = u' F := by
  rw [expTransposeHom_apply]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun S hS ↦ ?_
    rw [mem_boxOpen_finset_iff, Order.FreeFrame.mem_finsetCompact_iff] at hS
    obtain ⟨F₀, hF₀S, hsub⟩ := hS
    exact (Finset.inf_le hF₀S).trans (u'.monotone hsub)
  · have hmem : Topology.WithScott.toScott
        (Order.FreeFrame.finsetCompact ({F} : Finset (Finset G))) ∈ boxOpen (F : Set G) := by
      rw [finsetCompact_singleton_eq, mem_boxOpen_finset_iff, Order.FreeFrame.mem_principal_iff]
    have hsing : ({F} : Finset (Finset G)).inf u' = u' F := Finset.inf_singleton
    exact hsing ▸ le_iSup₂ (f := fun S (_ : Topology.WithScott.toScott
      (Order.FreeFrame.finsetCompact S) ∈ boxOpen (F : Set G)) ↦ S.inf u')
      ({F} : Finset (Finset G)) hmem

/-- `expTransposeHom u'` transports `freeFrameEvalOpen G` back to `u'` under
`freeFrameCoprodMapInl`. -/
@[simp] theorem freeFrameCoprodMapInl_expTransposeHom_evalOpen {G : Type u} {M : Type v}
    [Order.Frame M] (u' : Order.FreeFrameCoprod M G) :
    freeFrameCoprodMapInl (expTransposeHom u') (freeFrameEvalOpen G) = u' := by
  refine DFunLike.ext _ _ fun F ↦ ?_
  rw [freeFrameCoprodMapInl_apply, freeFrameEvalOpen_apply, expTransposeHom_boxOpen_finset]

private lemma mem_finset_inf_boxOpen_iff {G : Type u} (S : Finset (Finset G))
    (m : MachineSpacePt G) :
    m ∈ S.inf (fun F ↦ boxOpen (F : Set G)) ↔
      Order.FreeFrame.finsetCompact S ≤ Topology.WithScott.ofScott m := by
  classical
  have hmem : m ∈ S.inf (fun F ↦ boxOpen (F : Set G)) ↔ ∀ F ∈ S, m ∈ boxOpen (F : Set G) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert F T _ ih => simp [Finset.inf_insert, ih]
  rw [hmem, finsetCompact_le_iff]
  refine forall₂_congr fun F _ ↦ ?_
  have hm : m = Topology.WithScott.toScott (Topology.WithScott.ofScott m) := rfl
  conv_lhs => rw [hm]
  exact mem_boxOpen_finset_iff F (Topology.WithScott.ofScott m)

private lemma opens_eq_iSup_finset_inf_boxOpen {G : Type u} (V : MachineSpaceOpens G) :
    V = ⨆ (S : Finset (Finset G))
      (_ : Topology.WithScott.toScott (Order.FreeFrame.finsetCompact S) ∈ V),
      S.inf (fun F ↦ boxOpen (F : Set G)) := by
  refine le_antisymm ?_ ?_
  · intro m hmV
    classical
    let D : Set (MachineSpacePt G) :=
      {d | ∃ S : Finset (Finset G),
        Order.FreeFrame.finsetCompact S ≤ Topology.WithScott.ofScott m ∧
        Topology.WithScott.toScott (Order.FreeFrame.finsetCompact S) = d}
    have hDne : D.Nonempty :=
      ⟨Topology.WithScott.toScott (Order.FreeFrame.finsetCompact ∅), ∅,
        by rw [finsetCompact_empty_eq]; exact bot_le, rfl⟩
    have hDdir : DirectedOn (· ≤ ·) D := by
      rintro _ ⟨S₁, hS₁, rfl⟩ _ ⟨S₂, hS₂, rfl⟩
      refine ⟨Topology.WithScott.toScott (Order.FreeFrame.finsetCompact (S₁ ∪ S₂)),
        ⟨S₁ ∪ S₂, ?_, rfl⟩, ?_, ?_⟩
      · rw [finsetCompact_union_eq]
        exact sup_le hS₁ hS₂
      · change Order.FreeFrame.finsetCompact S₁ ≤ Order.FreeFrame.finsetCompact (S₁ ∪ S₂)
        rw [finsetCompact_union_eq]
        exact le_sup_left
      · change Order.FreeFrame.finsetCompact S₂ ≤ Order.FreeFrame.finsetCompact (S₁ ∪ S₂)
        rw [finsetCompact_union_eq]
        exact le_sup_right
    have hDlub : IsLUB D m := by
      refine ⟨?_, fun b hb ↦ ?_⟩
      · rintro _ ⟨S, hS, rfl⟩
        exact hS
      · change Topology.WithScott.ofScott m ≤ Topology.WithScott.ofScott b
        rw [Order.FreeFrame.eq_sSup_principal (Topology.WithScott.ofScott m)]
        refine sSup_le ?_
        rintro _ ⟨F, hFm, rfl⟩
        have hprin : Order.FreeFrame.finsetCompact ({F} : Finset (Finset G)) ≤
            Topology.WithScott.ofScott m := by
          rw [finsetCompact_singleton_eq]
          exact Order.FreeFrame.principal_le_iff.mpr hFm
        exact hb ⟨{F}, hprin, finsetCompact_singleton_eq F⟩
    have hVboth :=
      (Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := Set.univ)).mp V.isOpen
    have hVinacc : DirSupInacc (V : Set (MachineSpacePt G)) := dirSupInaccOn_univ.mp hVboth.2
    obtain ⟨_, ⟨S, hSm, rfl⟩, hSV⟩ := hVinacc hDne hDdir hDlub hmV
    rw [Opens.mem_iSup]
    refine ⟨S, ?_⟩
    rw [Opens.mem_iSup]
    exact ⟨hSV, (mem_finset_inf_boxOpen_iff S m).mpr hSm⟩
  · refine iSup₂_le fun S hSV m hm ↦ ?_
    have hle : Topology.WithScott.toScott (Order.FreeFrame.finsetCompact S) ≤ m :=
      (mem_finset_inf_boxOpen_iff S m).mp hm
    have hup : IsUpperSet (V : Set (MachineSpacePt G)) :=
      Topology.IsScott.isUpperSet_of_isOpen (D := Set.univ) V.isOpen
    exact hup hle hSV

/-- Universal adjunction equivalence for the exponential $\Sigma^{\Sigma^G}$:
`FrameHom (MachineSpaceOpens G) M ≃ Order.FreeFrameCoprod M G`. -/
noncomputable def expAdjunctionEquiv (G : Type u) (M : Type v) [Order.Frame M] :
    FrameHom (MachineSpaceOpens G) M ≃ Order.FreeFrameCoprod M G where
  toFun v := freeFrameCoprodMapInl v (freeFrameEvalOpen G)
  invFun u' := expTransposeHom u'
  left_inv v := by
    refine DFunLike.ext _ _ fun V ↦ ?_
    calc expTransposeHom (freeFrameCoprodMapInl v (freeFrameEvalOpen G)) V
        = ⨆ (S : Finset (Finset G))
            (_ : Topology.WithScott.toScott (Order.FreeFrame.finsetCompact S) ∈ V),
            S.inf (fun F ↦ v (boxOpen (F : Set G))) := by
          rw [expTransposeHom_apply]
          refine iSup_congr fun S ↦ iSup_congr fun _ ↦ ?_
          refine Finset.inf_congr rfl fun F _ ↦ ?_
          rw [freeFrameCoprodMapInl_apply, freeFrameEvalOpen_apply]
      _ = ⨆ (S : Finset (Finset G))
            (_ : Topology.WithScott.toScott (Order.FreeFrame.finsetCompact S) ∈ V),
            v (S.inf (fun F ↦ boxOpen (F : Set G))) := by
          refine iSup_congr fun S ↦ iSup_congr fun _ ↦ ?_
          exact (map_finset_inf v S (fun F ↦ boxOpen (F : Set G))).symm
      _ = v (⨆ (S : Finset (Finset G))
            (_ : Topology.WithScott.toScott (Order.FreeFrame.finsetCompact S) ∈ V),
            S.inf (fun F ↦ boxOpen (F : Set G))) := by
          rw [map_iSup]
          refine iSup_congr fun S ↦ ?_
          rw [map_iSup]
      _ = v V := congrArg v (opens_eq_iSup_finset_inf_boxOpen V).symm
  right_inv u' := freeFrameCoprodMapInl_expTransposeHom_evalOpen u'

/-- Forward evaluation of `expAdjunctionEquiv`. -/
@[simp] theorem expAdjunctionEquiv_apply {G : Type u} {M : Type v} [Order.Frame M]
    (v : FrameHom (MachineSpaceOpens G) M) :
    expAdjunctionEquiv G M v = freeFrameCoprodMapInl v (freeFrameEvalOpen G) := by
  dsimp [expAdjunctionEquiv]

/-- Inverse evaluation of `expAdjunctionEquiv`. -/
@[simp] theorem expAdjunctionEquiv_symm_apply {G : Type u} {M : Type v} [Order.Frame M]
    (u' : Order.FreeFrameCoprod M G) :
    (expAdjunctionEquiv G M).symm u' = expTransposeHom u' := by
  dsimp [expAdjunctionEquiv]

/-! ### Weak exponential property (Proposition 3.3) -/

/-- Functoriality of `coprodPresentationMapInl R` under composition of frame homomorphisms. -/
theorem coprodPresentationMapInl_comp {M₁ : Type u} {M₂ : Type v} {M₃ : Type w} {G : Type*}
    [Order.Frame M₁] [Order.Frame M₂] [Order.Frame M₃]
    (R : Set (Order.FreeFrame G × Order.FreeFrame G))
    (ψ : FrameHom M₂ M₃) (φ : FrameHom M₁ M₂) :
    coprodPresentationMapInl R (ψ.comp φ) =
      (coprodPresentationMapInl R ψ).comp (coprodPresentationMapInl R φ) := by
  refine DFunLike.ext _ _ fun q ↦ ?_
  obtain ⟨χ, rfl⟩ := coprodQuotHom_surjective M₁ R q
  rw [FrameHom.comp_apply, coprodPresentationMapInl_quotHom, coprodPresentationMapInl_quotHom,
    coprodPresentationMapInl_quotHom]
  congr 1
  refine DFunLike.ext _ _ fun F ↦ ?_
  simp

private lemma coprodPresentationMapInl_inl {M₁ : Type u} {M₂ : Type v} {G : Type*}
    [Order.Frame M₁] [Order.Frame M₂]
    (R : Set (Order.FreeFrame G × Order.FreeFrame G))
    (φ : FrameHom M₁ M₂) (a : M₁) :
    coprodPresentationMapInl R φ (CoprodPresentation.inl R a) =
      CoprodPresentation.inl R (φ a) := by
  rw [CoprodPresentation.inl_apply, coprodPresentationMapInl_quotHom,
    CoprodPresentation.inl_apply]
  congr 1
  refine DFunLike.ext _ _ fun F ↦ ?_
  simp

private lemma coprodPresentationMapInl_inr {M₁ : Type u} {M₂ : Type v} {G : Type*}
    [Order.Frame M₁] [Order.Frame M₂]
    (R : Set (Order.FreeFrame G × Order.FreeFrame G))
    (φ : FrameHom M₁ M₂) (u : Order.FramePresentation G R) :
    coprodPresentationMapInl R φ (CoprodPresentation.inr M₁ R u) =
      CoprodPresentation.inr M₂ R u := by
  have hcomp :
      (coprodPresentationMapInl R φ).comp (CoprodPresentation.inr M₁ R) =
        CoprodPresentation.inr M₂ R := by
    refine Order.FramePresentation.hom_ext fun g ↦ ?_
    simp only [FrameHom.comp_apply, Order.FramePresentation.of_def,
      CoprodPresentation.inr_quotHom, coprodPresentationMapInl_quotHom]
    congr 1
    refine DFunLike.ext _ _ fun F ↦ ?_
    rw [freeFrameCoprodMapInl_apply]
    by_cases hF : F ∈ Order.FreeFrame.of g
    · rw [Order.FreeFrameCoprod.inr_apply_of_mem hF, Order.FreeFrameCoprod.inr_apply_of_mem hF,
        map_top]
    · rw [Order.FreeFrameCoprod.inr_apply_of_notMem hF,
        Order.FreeFrameCoprod.inr_apply_of_notMem hF, map_bot]
  exact DFunLike.congr_fun hcomp u

/-- **Weak Exponential Property of Machine Space** (Proposition 3.3): for any frame `M` and
morphism `u : CoprodPresentation M R`, there exists `v : FrameHom (MachineSpaceOpens G) M` such
that `coprodPresentationMapInl R v (weakEvalOpen G R) = u`. -/
theorem weakExponential_lift {G : Type u}
    (R : Set (Order.FreeFrame G × Order.FreeFrame G))
    {M : Type v} [Order.Frame M] (u : CoprodPresentation M R) :
    ∃ v : FrameHom (MachineSpaceOpens G) M,
      coprodPresentationMapInl R v (weakEvalOpen G R) = u := by
  obtain ⟨u', hu'⟩ := coprodQuotHom_surjective M R u
  refine ⟨expTransposeHom u', ?_⟩
  rw [weakEvalOpen_def, coprodPresentationMapInl_quotHom,
    freeFrameCoprodMapInl_expTransposeHom_evalOpen, hu']

/-! ### Point-free quotient map and continuous section (Definition 3.5 & Proposition 3.6) -/

/-- Underlying Scott-space quotient map $\overline{q} : \Sigma^{\Sigma^G} \to \mathcal{O}X$
induced by `Order.FramePresentation.quotHom G R`. -/
noncomputable def pointfreeQuotMap (G : Type u)
    (R : Set (Order.FreeFrame G × Order.FreeFrame G))
    (m : MachineSpacePt G) : Topology.WithScott (Order.FramePresentation G R) :=
  Topology.WithScott.toScott
    (Order.FramePresentation.quotHom G R (Topology.WithScott.ofScott m))

/-- Continuity of `pointfreeQuotMap G R`. -/
theorem continuous_pointfreeQuotMap (G : Type u)
    (R : Set (Order.FreeFrame G × Order.FreeFrame G)) :
    Continuous (pointfreeQuotMap G R) := by
  refine (Topology.IsScott.scottContinuousOn_iff_continuous (D := Set.univ)
    (fun _ _ _ ↦ Set.mem_univ _)).mp ?_
  intro D _ hDne _ u hDlub
  have hDlub' : IsLUB (Topology.WithScott.ofScott '' D) (Topology.WithScott.ofScott u) := by
    refine ⟨?_, fun B hB ↦ hDlub.2 fun d hdD ↦ hB ⟨d, hdD, rfl⟩⟩
    rintro _ ⟨d, hdD, rfl⟩
    exact hDlub.1 hdD
  have hu_eq : Topology.WithScott.ofScott u = sSup (Topology.WithScott.ofScott '' D) :=
    hDlub'.unique (isLUB_sSup _)
  refine ⟨?_, fun B hB ↦ ?_⟩
  · rintro _ ⟨m, hmD, rfl⟩
    exact OrderHomClass.mono (Order.FramePresentation.quotHom G R) (hDlub.1 hmD)
  · have hsup : Topology.WithScott.ofScott (pointfreeQuotMap G R u) =
        sSup (Topology.WithScott.ofScott '' (pointfreeQuotMap G R '' D)) := by
      rw [pointfreeQuotMap, Topology.WithScott.ofScott_toScott, hu_eq, map_sSup]
      refine le_antisymm (sSup_le ?_) (sSup_le ?_)
      · rintro _ ⟨_, ⟨y, hyD, rfl⟩, rfl⟩
        exact le_sSup (Set.mem_image_of_mem _ (Set.mem_image_of_mem _ hyD))
      · rintro _ ⟨_, ⟨y, hyD, rfl⟩, rfl⟩
        exact le_sSup (Set.mem_image_of_mem _ (Set.mem_image_of_mem _ hyD))
    change Topology.WithScott.ofScott (pointfreeQuotMap G R u) ≤ Topology.WithScott.ofScott B
    rw [hsup]
    exact sSup_le fun _ ⟨_, ⟨y, hyD, rfl⟩, hEq⟩ ↦ hEq ▸ hB ⟨y, hyD, rfl⟩

/-- Point-free quotient frame homomorphism
$q^* : \mathcal{O}(\Sigma^X) \to \mathcal{O}(\Sigma^{\Sigma^G})$ defined by precomposition with
`pointfreeQuotMap G R`. -/
noncomputable def pointfreeQuotStar (G : Type u)
    (R : Set (Order.FreeFrame G × Order.FreeFrame G)) :
    FrameHom (Opens (Topology.WithScott (Order.FramePresentation G R))) (MachineSpaceOpens G) :=
  Opens.comap ⟨pointfreeQuotMap G R, continuous_pointfreeQuotMap G R⟩

/-- Membership characterization for `pointfreeQuotStar G R U`. -/
@[simp, grind =] theorem mem_pointfreeQuotStar_iff (G : Type u)
    (R : Set (Order.FreeFrame G × Order.FreeFrame G))
    (U : Opens (Topology.WithScott (Order.FramePresentation G R)))
    (m : MachineSpacePt G) :
    m ∈ pointfreeQuotStar G R U ↔ pointfreeQuotMap G R m ∈ U :=
  Iff.rfl

private abbrev withScottContinuousPreorder {L : Type u} [Preorder L]
    [Order.IsContinuousPreorder L] :
    Order.IsContinuousPreorder (Topology.WithScott L) :=
  ‹Order.IsContinuousPreorder L›

/-- Canonical evaluation open $\mathrm{ev}^*(\top_\Sigma)$ in
`CoprodPresentation (Opens (Topology.WithScott (Order.FramePresentation G R))) R` for a locally
compact (continuous) presentation. -/
noncomputable def locCptEvalOpen (G : Type u)
    (R : Set (Order.FreeFrame G × Order.FreeFrame G))
    [Order.IsContinuousPreorder (Order.FramePresentation G R)] :
    CoprodPresentation (Opens (Topology.WithScott (Order.FramePresentation G R))) R :=
  let _ := withScottContinuousPreorder (L := Order.FramePresentation G R)
  ⨆ w : Order.FramePresentation G R,
    CoprodPresentation.inl R
      ⟨Order.wayBelowIoi (Topology.WithScott.toScott w),
        Topology.IsScott.isOpen_wayBelowIoi (Topology.WithScott.toScott w)⟩ ⊓
    CoprodPresentation.inr (Opens (Topology.WithScott (Order.FramePresentation G R))) R w

private lemma weakEvalOpen_eq_iSup_finset {G : Type u}
    (R : Set (Order.FreeFrame G × Order.FreeFrame G)) :
    weakEvalOpen G R =
      ⨆ F : Finset G,
        CoprodPresentation.inl R (boxOpen (F : Set G)) ⊓
        CoprodPresentation.inr (MachineSpaceOpens G) R
          (Order.FramePresentation.quotHom G R (Order.FreeFrame.principal F)) := by
  rw [weakEvalOpen_def]
  conv_lhs =>
    rw [Order.FreeFrameCoprod.eq_iSup_inl_inf_inr_principal (freeFrameEvalOpen G), map_iSup]
  refine iSup_congr fun F ↦ ?_
  rw [map_inf, freeFrameEvalOpen_apply, CoprodPresentation.inl_apply,
    CoprodPresentation.inr_quotHom]

private lemma pointfreeQuotStar_wayBelowIoi_le (G : Type u)
    (R : Set (Order.FreeFrame G × Order.FreeFrame G))
    [Order.IsContinuousPreorder (Order.FramePresentation G R)]
    (w : Order.FramePresentation G R) :
    let _ := withScottContinuousPreorder (L := Order.FramePresentation G R)
    pointfreeQuotStar G R
      ⟨Order.wayBelowIoi (Topology.WithScott.toScott w),
        Topology.IsScott.isOpen_wayBelowIoi (Topology.WithScott.toScott w)⟩ ≤
      ⨆ (S : Finset (Finset G))
        (_ : w ≤ Order.FramePresentation.quotHom G R (Order.FreeFrame.finsetCompact S)),
        S.inf (fun F ↦ boxOpen (F : Set G)) := by
  dsimp only
  intro m hm
  rw [mem_pointfreeQuotStar_iff] at hm
  change Order.WayBelow w
    (Order.FramePresentation.quotHom G R (Topology.WithScott.ofScott m)) at hm
  classical
  let q := Order.FramePresentation.quotHom G R
  let D : Set (Order.FramePresentation G R) :=
    {d | ∃ S : Finset (Finset G),
      Order.FreeFrame.finsetCompact S ≤ Topology.WithScott.ofScott m ∧
      q (Order.FreeFrame.finsetCompact S) = d}
  have hDne : D.Nonempty :=
    ⟨q (Order.FreeFrame.finsetCompact ∅), ∅,
      by rw [finsetCompact_empty_eq]; exact bot_le, rfl⟩
  have hDdir : DirectedOn (· ≤ ·) D := by
    rintro _ ⟨S₁, hS₁, rfl⟩ _ ⟨S₂, hS₂, rfl⟩
    refine ⟨q (Order.FreeFrame.finsetCompact (S₁ ∪ S₂)), ⟨S₁ ∪ S₂, ?_, rfl⟩, ?_, ?_⟩
    · rw [finsetCompact_union_eq]
      exact sup_le hS₁ hS₂
    · exact OrderHomClass.mono q (by rw [finsetCompact_union_eq]; exact le_sup_left)
    · exact OrderHomClass.mono q (by rw [finsetCompact_union_eq]; exact le_sup_right)
  have hDsup : q (Topology.WithScott.ofScott m) ≤ sSup D := by
    conv_lhs => rw [Order.FreeFrame.eq_sSup_principal (Topology.WithScott.ofScott m)]
    rw [map_sSup]
    refine sSup_le ?_
    rintro _ ⟨_, ⟨F, hFm, rfl⟩, rfl⟩
    have hprin : Order.FreeFrame.finsetCompact ({F} : Finset (Finset G)) ≤
        Topology.WithScott.ofScott m := by
      rw [finsetCompact_singleton_eq]
      exact Order.FreeFrame.principal_le_iff.mpr hFm
    have heq : q (Order.FreeFrame.finsetCompact ({F} : Finset (Finset G))) =
        q (Order.FreeFrame.principal F) := by
      rw [finsetCompact_singleton_eq]
    exact heq ▸ le_sSup ⟨{F}, hprin, rfl⟩
  obtain ⟨_, ⟨S, hSm, rfl⟩, hwS⟩ := (Order.wayBelow_iff_sSup.mp hm) hDne hDdir hDsup
  rw [Opens.mem_iSup]
  refine ⟨S, ?_⟩
  rw [Opens.mem_iSup]
  exact ⟨hwS, (mem_finset_inf_boxOpen_iff S m).mpr hSm⟩

/-- Compatibility of `pointfreeQuotStar` with `locCptEvalOpen` and `weakEvalOpen` (Definition 3.5):
`(q^* ⊕ id)(ev^*(⊤_Σ)) = \widetilde{ev}^*(⊤_Σ)`. -/
theorem coprodPresentationMapInl_pointfreeQuotStar_locCptEvalOpen {G : Type u}
    (R : Set (Order.FreeFrame G × Order.FreeFrame G))
    [Order.IsContinuousPreorder (Order.FramePresentation G R)] :
    coprodPresentationMapInl R (pointfreeQuotStar G R) (locCptEvalOpen G R) =
      weakEvalOpen G R := by
  let _ := withScottContinuousPreorder (L := Order.FramePresentation G R)
  let q := Order.FramePresentation.quotHom G R
  let qStar := pointfreeQuotStar G R
  have hmap : coprodPresentationMapInl R qStar (locCptEvalOpen G R) =
      ⨆ w : Order.FramePresentation G R,
        CoprodPresentation.inl R
          (qStar ⟨Order.wayBelowIoi (Topology.WithScott.toScott w),
            Topology.IsScott.isOpen_wayBelowIoi (Topology.WithScott.toScott w)⟩) ⊓
        CoprodPresentation.inr (MachineSpaceOpens G) R w := by
    dsimp [locCptEvalOpen]
    rw [map_iSup]
    refine iSup_congr fun w ↦ ?_
    rw [map_inf, coprodPresentationMapInl_inl, coprodPresentationMapInl_inr]
  rw [hmap, weakEvalOpen_eq_iSup_finset]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun w ↦ ?_
    have hle1 : CoprodPresentation.inl R
        (qStar ⟨Order.wayBelowIoi (Topology.WithScott.toScott w),
          Topology.IsScott.isOpen_wayBelowIoi (Topology.WithScott.toScott w)⟩) ≤
        ⨆ (S : Finset (Finset G)) (_ : w ≤ q (Order.FreeFrame.finsetCompact S)),
          CoprodPresentation.inl R (S.inf (fun F ↦ boxOpen (F : Set G))) := by
      have hsub := OrderHomClass.mono (CoprodPresentation.inl (M := MachineSpaceOpens G) R)
        (pointfreeQuotStar_wayBelowIoi_le G R w)
      rw [map_iSup] at hsub
      refine hsub.trans (iSup_le fun S ↦ ?_)
      rw [map_iSup]
      exact iSup_le fun hS ↦ le_iSup₂ (f := fun S' (_ : w ≤ q (Order.FreeFrame.finsetCompact S')) ↦
        CoprodPresentation.inl R (S'.inf (fun F ↦ boxOpen (F : Set G)))) S hS
    calc CoprodPresentation.inl R
          (qStar ⟨Order.wayBelowIoi (Topology.WithScott.toScott w),
            Topology.IsScott.isOpen_wayBelowIoi (Topology.WithScott.toScott w)⟩) ⊓
          CoprodPresentation.inr (MachineSpaceOpens G) R w
        ≤ (⨆ (S : Finset (Finset G)) (_ : w ≤ q (Order.FreeFrame.finsetCompact S)),
            CoprodPresentation.inl R (S.inf (fun F ↦ boxOpen (F : Set G)))) ⊓
          CoprodPresentation.inr (MachineSpaceOpens G) R w :=
            inf_le_inf_right _ hle1
      _ = ⨆ (S : Finset (Finset G)) (_ : w ≤ q (Order.FreeFrame.finsetCompact S)),
            CoprodPresentation.inl R (S.inf (fun F ↦ boxOpen (F : Set G))) ⊓
            CoprodPresentation.inr (MachineSpaceOpens G) R w := by
            rw [iSup₂_inf_eq]
      _ ≤ ⨆ F : Finset G,
            CoprodPresentation.inl R (boxOpen (F : Set G)) ⊓
            CoprodPresentation.inr (MachineSpaceOpens G) R (q (Order.FreeFrame.principal F)) := by
            refine iSup₂_le fun S hwS ↦ ?_
            have hqS : q (Order.FreeFrame.finsetCompact S) =
                ⨆ F ∈ S, q (Order.FreeFrame.principal F) := by
              rw [Order.FreeFrame.finsetCompact_def, map_iSup]
              exact iSup_congr fun F ↦ map_iSup q _
            have hinr : CoprodPresentation.inr (MachineSpaceOpens G) R w ≤
                ⨆ F ∈ S, CoprodPresentation.inr (MachineSpaceOpens G) R
                  (q (Order.FreeFrame.principal F)) := by
              have hle := OrderHomClass.mono
                (CoprodPresentation.inr (MachineSpaceOpens G) R) (hqS ▸ hwS)
              rw [map_iSup] at hle
              refine hle.trans (iSup_le fun F ↦ ?_)
              rw [map_iSup]
              exact iSup_le fun hFS ↦ le_iSup₂ (f := fun F' (_ : F' ∈ S) ↦
                CoprodPresentation.inr (MachineSpaceOpens G) R (q (Order.FreeFrame.principal F')))
                F hFS
            calc CoprodPresentation.inl R (S.inf (fun F ↦ boxOpen (F : Set G))) ⊓
                  CoprodPresentation.inr (MachineSpaceOpens G) R w
                ≤ CoprodPresentation.inl R (S.inf (fun F ↦ boxOpen (F : Set G))) ⊓
                  (⨆ F ∈ S, CoprodPresentation.inr (MachineSpaceOpens G) R
                    (q (Order.FreeFrame.principal F))) :=
                  inf_le_inf_left _ hinr
              _ = ⨆ F ∈ S,
                    CoprodPresentation.inl R (S.inf (fun F' ↦ boxOpen (F' : Set G))) ⊓
                    CoprodPresentation.inr (MachineSpaceOpens G) R
                      (q (Order.FreeFrame.principal F)) := by
                  rw [inf_iSup₂_eq]
              _ ≤ ⨆ F : Finset G,
                    CoprodPresentation.inl R (boxOpen (F : Set G)) ⊓
                    CoprodPresentation.inr (MachineSpaceOpens G) R
                      (q (Order.FreeFrame.principal F)) := by
                  refine iSup₂_le fun F hFS ↦ ?_
                  have hbox : CoprodPresentation.inl R (S.inf (fun F' ↦ boxOpen (F' : Set G))) ≤
                      CoprodPresentation.inl R (boxOpen (F : Set G)) :=
                    OrderHomClass.mono (CoprodPresentation.inl R) (Finset.inf_le hFS)
                  exact (inf_le_inf_right _ hbox).trans (le_iSup (fun F' : Finset G ↦
                    CoprodPresentation.inl R (boxOpen (F' : Set G)) ⊓
                    CoprodPresentation.inr (MachineSpaceOpens G) R
                      (q (Order.FreeFrame.principal F'))) F)
  · refine iSup_le fun F ↦ ?_
    have hqF : q (Order.FreeFrame.principal F) =
        ⨆ (w : Order.FramePresentation G R)
          (_ : w ∈ {x | Order.WayBelow x (q (Order.FreeFrame.principal F))}), w := by
      conv_lhs => rw [← Order.sSup_wayBelow_eq (q (Order.FreeFrame.principal F)), sSup_eq_iSup]
    have hinr : CoprodPresentation.inr (MachineSpaceOpens G) R (q (Order.FreeFrame.principal F)) =
        ⨆ (w : Order.FramePresentation G R)
          (_ : w ∈ {x | Order.WayBelow x (q (Order.FreeFrame.principal F))}),
          CoprodPresentation.inr (MachineSpaceOpens G) R w := by
      conv_lhs => rw [hqF, map_iSup]
      exact iSup_congr fun w ↦ map_iSup _ _
    rw [hinr, inf_iSup₂_eq]
    refine iSup₂_le fun w hw ↦ ?_
    have hw' : Order.WayBelow w (q (Order.FreeFrame.principal F)) := hw
    have hbox : boxOpen (F : Set G) ≤
        qStar ⟨Order.wayBelowIoi (Topology.WithScott.toScott w),
          Topology.IsScott.isOpen_wayBelowIoi (Topology.WithScott.toScott w)⟩ := by
      intro m hm
      have hm' : Topology.WithScott.toScott (Topology.WithScott.ofScott m) ∈
          boxOpen (F : Set G) := hm
      rw [mem_boxOpen_finset_iff] at hm'
      have hle : q (Order.FreeFrame.principal F) ≤ q (Topology.WithScott.ofScott m) :=
        OrderHomClass.mono q (Order.FreeFrame.principal_le_iff.mpr hm')
      exact hw'.mono le_rfl hle
    exact (inf_le_inf_right _ (OrderHomClass.mono (CoprodPresentation.inl R) hbox)).trans
      (le_iSup (fun w' : Order.FramePresentation G R ↦
        CoprodPresentation.inl R
          (qStar ⟨Order.wayBelowIoi (Topology.WithScott.toScott w'),
            Topology.IsScott.isOpen_wayBelowIoi (Topology.WithScott.toScott w')⟩) ⊓
        CoprodPresentation.inr (MachineSpaceOpens G) R w') w)

private def evalAtPointFrameHom {L : Type u} [Order.Frame L] (x : Topology.WithScott L) :
    FrameHom (Opens (Topology.WithScott L)) L where
  toFun U := ⨆ (_ : x ∈ U), (⊤ : L)
  map_inf' U V := by
    classical
    rw [Opens.mem_inf]
    by_cases hxU : x ∈ U <;> by_cases hxV : x ∈ V <;> simp [hxU, hxV]
  map_top' := by simp
  map_sSup' 𝒮 := by
    rw [Opens.mem_sSup]
    refine le_antisymm ?_ ?_
    · refine iSup_le fun ⟨U, hU𝒮, hxU⟩ ↦ ?_
      exact le_sSup (s := (fun V ↦ ⨆ (_ : x ∈ V), (⊤ : L)) '' 𝒮) ⟨U, hU𝒮, by simp [hxU]⟩
    · refine sSup_le ?_
      rintro _ ⟨U, hU𝒮, rfl⟩
      refine iSup_le fun hxU ↦ ?_
      exact le_iSup (fun (_ : ∃ V ∈ 𝒮, x ∈ V) ↦ (⊤ : L)) ⟨U, hU𝒮, hxU⟩

private lemma evalAtPointFrameHom_apply {L : Type u} [Order.Frame L]
    (x : Topology.WithScott L) (U : Opens (Topology.WithScott L)) :
    evalAtPointFrameHom x U = ⨆ (_ : x ∈ U), (⊤ : L) := by
  dsimp [evalAtPointFrameHom]

private lemma wayBelowIoiOpen_inf_le {L : Type u} [Order.Frame L]
    [Order.IsContinuousPreorder L] (w₁ w₂ : L) :
    let _ := withScottContinuousPreorder (L := L)
    (⟨Order.wayBelowIoi (Topology.WithScott.toScott w₁),
        Topology.IsScott.isOpen_wayBelowIoi (Topology.WithScott.toScott w₁)⟩ :
        Opens (Topology.WithScott L)) ⊓
      ⟨Order.wayBelowIoi (Topology.WithScott.toScott w₂),
        Topology.IsScott.isOpen_wayBelowIoi (Topology.WithScott.toScott w₂)⟩ ≤
    ⟨Order.wayBelowIoi (Topology.WithScott.toScott (w₁ ⊔ w₂)),
      Topology.IsScott.isOpen_wayBelowIoi (Topology.WithScott.toScott (w₁ ⊔ w₂))⟩ := by
  dsimp only
  intro y hy
  have h1 : Order.WayBelow w₁ (Topology.WithScott.ofScott y) := hy.1
  have h2 : Order.WayBelow w₂ (Topology.WithScott.ofScott y) := hy.2
  exact h1.sup_left h2

/-- Uniqueness property of the exponential $\Sigma^X$: any frame endomorphism of
`Opens (Topology.WithScott (Order.FramePresentation G R))` preserving `locCptEvalOpen G R` is the
identity. -/
theorem locCptExp_hom_ext {G : Type u}
    (R : Set (Order.FreeFrame G × Order.FreeFrame G))
    [Order.IsContinuousPreorder (Order.FramePresentation G R)]
    {ψ : FrameHom (Opens (Topology.WithScott (Order.FramePresentation G R)))
      (Opens (Topology.WithScott (Order.FramePresentation G R)))}
    (hψ : coprodPresentationMapInl R ψ (locCptEvalOpen G R) = locCptEvalOpen G R) :
    ψ = FrameHom.id _ := by
  let _ := withScottContinuousPreorder (L := Order.FramePresentation G R)
  let wbOpen : Order.FramePresentation G R →
      Opens (Topology.WithScott (Order.FramePresentation G R)) := fun w ↦
    ⟨Order.wayBelowIoi (Topology.WithScott.toScott w),
      Topology.IsScott.isOpen_wayBelowIoi (Topology.WithScott.toScott w)⟩
  have hpoint : ∀ x : Topology.WithScott (Order.FramePresentation G R),
      sSup {w : Order.FramePresentation G R | x ∈ ψ (wbOpen w)} =
        Topology.WithScott.ofScott x := by
    intro x
    let Φ := CoprodPresentation.lift (evalAtPointFrameHom x)
      (FrameHom.id (Order.FramePresentation G R))
    have hΦ := congrArg Φ hψ
    have hlhs : Φ (coprodPresentationMapInl R ψ (locCptEvalOpen G R)) =
        sSup {w : Order.FramePresentation G R | x ∈ ψ (wbOpen w)} := by
      have hmap : coprodPresentationMapInl R ψ (locCptEvalOpen G R) =
          ⨆ w : Order.FramePresentation G R, CoprodPresentation.inl R (ψ (wbOpen w)) ⊓
            CoprodPresentation.inr (Opens (Topology.WithScott (Order.FramePresentation G R))) R
              w := by
        dsimp [locCptEvalOpen]
        rw [map_iSup]
        refine iSup_congr fun w ↦ ?_
        rw [map_inf, coprodPresentationMapInl_inl, coprodPresentationMapInl_inr]
      rw [hmap, map_iSup]
      refine le_antisymm (iSup_le fun w ↦ ?_) (sSup_le ?_)
      · rw [map_inf, CoprodPresentation.lift_inl, CoprodPresentation.lift_inr,
          FrameHom.id_apply, evalAtPointFrameHom_apply]
        by_cases hxw : x ∈ ψ (wbOpen w)
        · have h1 : (⨆ (_ : x ∈ ψ (wbOpen w)), (⊤ : Order.FramePresentation G R)) ⊓ w = w := by
            simp [hxw]
          rw [h1]
          exact le_sSup hxw
        · have h0 : (⨆ (_ : x ∈ ψ (wbOpen w)), (⊤ : Order.FramePresentation G R)) ⊓ w = ⊥ := by
            simp [hxw]
          rw [h0]
          exact bot_le
      · intro w hxw
        have hxw' : x ∈ ψ (wbOpen w) := hxw
        have h1 : Φ (CoprodPresentation.inl R (ψ (wbOpen w)) ⊓
            CoprodPresentation.inr (Opens (Topology.WithScott (Order.FramePresentation G R))) R
              w) = w := by
          rw [map_inf, CoprodPresentation.lift_inl, CoprodPresentation.lift_inr,
            FrameHom.id_apply, evalAtPointFrameHom_apply]
          simp [hxw']
        exact h1 ▸ le_iSup (fun w' : Order.FramePresentation G R ↦
          Φ (CoprodPresentation.inl R (ψ (wbOpen w')) ⊓
            CoprodPresentation.inr (Opens (Topology.WithScott (Order.FramePresentation G R))) R
              w')) w
    have hrhs : Φ (locCptEvalOpen G R) = Topology.WithScott.ofScott x := by
      dsimp [locCptEvalOpen]
      rw [map_iSup]
      refine le_antisymm (iSup_le fun w ↦ ?_) ?_
      · rw [map_inf, CoprodPresentation.lift_inl, CoprodPresentation.lift_inr,
          FrameHom.id_apply, evalAtPointFrameHom_apply]
        by_cases hxw : x ∈ wbOpen w
        · exact inf_le_right.trans (Order.WayBelow.le_of_preorder hxw)
        · have h0 : (⨆ (_ : x ∈ wbOpen w), (⊤ : Order.FramePresentation G R)) ⊓ w = ⊥ := by
            simp [hxw]
          rw [h0]
          exact bot_le
      · conv_lhs =>
          rw [← Order.sSup_wayBelow_eq (L := Order.FramePresentation G R)
            (Topology.WithScott.ofScott x)]
        refine sSup_le fun w hw ↦ ?_
        have hxw : x ∈ wbOpen w := hw
        have h1 : Φ (CoprodPresentation.inl R (wbOpen w) ⊓
            CoprodPresentation.inr (Opens (Topology.WithScott (Order.FramePresentation G R))) R
              w) = w := by
          rw [map_inf, CoprodPresentation.lift_inl, CoprodPresentation.lift_inr,
            FrameHom.id_apply, evalAtPointFrameHom_apply]
          simp [hxw]
        exact h1 ▸ le_iSup (fun w' : Order.FramePresentation G R ↦
          Φ (CoprodPresentation.inl R (wbOpen w') ⊓
            CoprodPresentation.inr (Opens (Topology.WithScott (Order.FramePresentation G R))) R
              w')) w
    rw [hlhs, hrhs] at hΦ
    exact hΦ
  refine DFunLike.ext _ _ fun U ↦ ?_
  ext x
  change x ∈ ψ U ↔ x ∈ U
  constructor
  · intro hxψ
    have hUeq : U = ⨆ (u : Order.FramePresentation G R)
        (_ : Topology.WithScott.toScott u ∈ U), wbOpen u := by
      ext y
      rw [SetLike.mem_coe, SetLike.mem_coe, Opens.mem_iSup]
      simp only [Opens.mem_iSup, exists_prop]
      refine ⟨fun hyU ↦ ?_, ?_⟩
      · obtain ⟨u, huU, huy⟩ :=
          ((Topology.IsScott.isOpen_iff_wayBelow
            (P := Topology.WithScott (Order.FramePresentation G R))).mp U.isOpen).2 y hyU
        exact ⟨u, huU, huy⟩
      · rintro ⟨u, huU, huy⟩
        have hup : IsUpperSet (U : Set (Topology.WithScott (Order.FramePresentation G R))) :=
          Topology.IsScott.isUpperSet_of_isOpen (D := Set.univ) U.isOpen
        exact hup (Order.WayBelow.le_of_preorder huy) huU
    have hxsup : x ∈ ⨆ (u : Order.FramePresentation G R)
        (_ : Topology.WithScott.toScott u ∈ U), ψ (wbOpen u) := by
      have hψU : ψ U = ⨆ (u : Order.FramePresentation G R)
          (_ : Topology.WithScott.toScott u ∈ U), ψ (wbOpen u) := by
        conv_lhs => rw [hUeq]
        rw [map_iSup]
        exact iSup_congr fun u ↦ map_iSup ψ _
      rwa [hψU] at hxψ
    rw [Opens.mem_iSup] at hxsup
    obtain ⟨u, hxu⟩ := hxsup
    rw [Opens.mem_iSup] at hxu
    obtain ⟨huU, hxuψ⟩ := hxu
    have hule : u ≤ Topology.WithScott.ofScott x :=
      (le_sSup (s := {w : Order.FramePresentation G R | x ∈ ψ (wbOpen w)}) hxuψ).trans_eq
        (hpoint x)
    have hup : IsUpperSet (U : Set (Topology.WithScott (Order.FramePresentation G R))) :=
      Topology.IsScott.isUpperSet_of_isOpen (D := Set.univ) U.isOpen
    exact hup hule huU
  · intro hxU
    obtain ⟨u, huU, hux⟩ :=
      ((Topology.IsScott.isOpen_iff_wayBelow
        (P := Topology.WithScott (Order.FramePresentation G R))).mp U.isOpen).2 x hxU
    let Sx : Set (Order.FramePresentation G R) := {w | x ∈ ψ (wbOpen w)}
    have hSx_ne : Sx.Nonempty := by
      refine ⟨⊥, ?_⟩
      have htop : wbOpen ⊥ = ⊤ := by
        ext y
        change Order.WayBelow (⊥ : Order.FramePresentation G R) (Topology.WithScott.ofScott y) ↔
          True
        simp
      change x ∈ ψ (wbOpen ⊥)
      rw [htop, map_top]
      exact Opens.mem_top x
    have hSx_dir : DirectedOn (· ≤ ·) Sx := by
      intro w₁ hw₁ w₂ hw₂
      refine ⟨w₁ ⊔ w₂, ?_, le_sup_left, le_sup_right⟩
      have hmem12 : x ∈ ψ (wbOpen w₁ ⊓ wbOpen w₂) := by
        rw [map_inf]
        exact ⟨hw₁, hw₂⟩
      exact OrderHomClass.mono ψ (wayBelowIoiOpen_inf_le w₁ w₂) hmem12
    have hux' : Order.WayBelow (Topology.WithScott.ofScott u) (sSup Sx) := by
      rw [hpoint x]
      exact hux
    obtain ⟨w, hxw, huw⟩ :=
      (Order.wayBelow_iff_sSup (L := Order.FramePresentation G R).mp hux') hSx_ne hSx_dir le_rfl
    have hwb_le : wbOpen w ≤ U := by
      intro y hy
      have hup : IsUpperSet (U : Set (Topology.WithScott (Order.FramePresentation G R))) :=
        Topology.IsScott.isUpperSet_of_isOpen (D := Set.univ) U.isOpen
      exact hup (huw.trans (Order.WayBelow.le_of_preorder hy)) huU
    exact OrderHomClass.mono ψ hwb_le hxw

/-- **Section from $\Sigma^X$ to Machine Space** (Proposition 3.6): when
`L := Order.FramePresentation G R` is continuous (locally compact), there exists a frame
homomorphism section `sStar` of `pointfreeQuotStar G R` preserving the evaluation open. -/
theorem exists_pointfreeSection {G : Type u}
    (R : Set (Order.FreeFrame G × Order.FreeFrame G))
    [Order.IsContinuousPreorder (Order.FramePresentation G R)] :
    ∃ sStar : FrameHom (MachineSpaceOpens G)
      (Opens (Topology.WithScott (Order.FramePresentation G R))),
      sStar.comp (pointfreeQuotStar G R) = FrameHom.id _ ∧
      coprodPresentationMapInl R sStar (weakEvalOpen G R) = locCptEvalOpen G R := by
  obtain ⟨sStar, hsStar_eval⟩ := weakExponential_lift R (locCptEvalOpen G R)
  refine ⟨sStar, ?_, hsStar_eval⟩
  refine locCptExp_hom_ext R ?_
  rw [coprodPresentationMapInl_comp, FrameHom.comp_apply,
    coprodPresentationMapInl_pointfreeQuotStar_locCptEvalOpen, hsStar_eval]

/-! ### Triquotients and semi-open quotients (Section 3.2.2) -/

/-- A frame homomorphism `fStar : FrameHom M L` represents a *triquotient* locale map (Definition
3.11) if there exists a Scott-continuous map `fSharp : L → M` satisfying Frobenius-like
identities `fSharp (a ⊓ fStar b) = fSharp a ⊓ b` and `fSharp (a ⊔ fStar b) = fSharp a ⊔ b`. -/
def IsTriquotient {L : Type u} {M : Type v} [Order.Frame L] [Order.Frame M]
    (fStar : FrameHom M L) : Prop :=
  ∃ fSharp : L → M, ScottContinuous fSharp ∧
    (∀ a b, fSharp (a ⊓ fStar b) = fSharp a ⊓ b) ∧
    (∀ a b, fSharp (a ⊔ fStar b) = fSharp a ⊔ b)

/-- Unfolding equation for `IsTriquotient`. -/
theorem isTriquotient_def {L : Type u} {M : Type v} [Order.Frame L] [Order.Frame M]
    (fStar : FrameHom M L) :
    IsTriquotient fStar =
      (∃ fSharp : L → M, ScottContinuous fSharp ∧
        (∀ a b, fSharp (a ⊓ fStar b) = fSharp a ⊓ b) ∧
        (∀ a b, fSharp (a ⊔ fStar b) = fSharp a ⊔ b)) := by
  dsimp [IsTriquotient]

/-- Equivalence characterization for `IsTriquotient`. -/
@[simp, grind =] theorem isTriquotient_iff {L : Type u} {M : Type v} [Order.Frame L] [Order.Frame M]
    {fStar : FrameHom M L} :
    IsTriquotient fStar ↔
      ∃ fSharp : L → M, ScottContinuous fSharp ∧
        (∀ a b, fSharp (a ⊓ fStar b) = fSharp a ⊓ b) ∧
        (∀ a b, fSharp (a ⊔ fStar b) = fSharp a ⊔ b) := Iff.rfl

/-- Any triquotiency assignment `fSharp` for `fStar` is automatically a left inverse to `fStar`. -/
theorem triquotiency_retract {L : Type u} {M : Type v} [Order.Frame L] [Order.Frame M]
    {fStar : FrameHom M L} {fSharp : L → M}
    (h_inf : ∀ a b, fSharp (a ⊓ fStar b) = fSharp a ⊓ b)
    (h_sup : ∀ a b, fSharp (a ⊔ fStar b) = fSharp a ⊔ b) (b : M) :
    fSharp (fStar b) = b := by
  have htop : fSharp ⊤ = ⊤ := by
    calc fSharp ⊤ = fSharp (⊥ ⊔ fStar ⊤) := by rw [map_top, sup_top_eq]
      _ = fSharp ⊥ ⊔ ⊤ := h_sup ⊥ ⊤
      _ = ⊤ := sup_top_eq (fSharp ⊥)
  calc fSharp (fStar b) = fSharp (⊤ ⊓ fStar b) := by rw [top_inf_eq]
    _ = fSharp ⊤ ⊓ b := h_inf ⊤ b
    _ = ⊤ ⊓ b := by rw [htop]
    _ = b := top_inf_eq b

/-- Any triquotient `fStar` admits a Scott-continuous retraction `fSharp`. -/
theorem IsTriquotient.retract_of_surjective {L : Type u} {M : Type v}
    [Order.Frame L] [Order.Frame M] {fStar : FrameHom M L}
    (hf : IsTriquotient fStar) :
    ∃ fSharp : L → M, ScottContinuous fSharp ∧ ∀ b : M, fSharp (fStar b) = b := by
  obtain ⟨fSharp, hscott, h_inf, h_sup⟩ := hf
  exact ⟨fSharp, hscott, triquotiency_retract h_inf h_sup⟩

/-- Any triquotient frame homomorphism `fStar` is injective (point-free surjectivity). -/
theorem IsTriquotient.injective {L : Type u} {M : Type v} [Order.Frame L] [Order.Frame M]
    {fStar : FrameHom M L} (hf : IsTriquotient fStar) :
    Function.Injective fStar := by
  obtain ⟨fSharp, _, hret⟩ := hf.retract_of_surjective
  exact Function.LeftInverse.injective hret

/-- **Triquotient Reconstruction of Evaluation** (Proposition 3.12): if `t` is a triquotiency
assignment for `coprodPresentationMapInl R (pointfreeQuotStar G R)`, then
`t (weakEvalOpen G R) = locCptEvalOpen G R`. -/
theorem triquotient_reconstructs_eval {G : Type u}
    (R : Set (Order.FreeFrame G × Order.FreeFrame G))
    [Order.IsContinuousPreorder (Order.FramePresentation G R)]
    (t : CoprodPresentation (MachineSpaceOpens G) R →
      CoprodPresentation (Opens (Topology.WithScott (Order.FramePresentation G R))) R)
    (h_inf : ∀ a b,
      t (a ⊓ coprodPresentationMapInl R (pointfreeQuotStar G R) b) = t a ⊓ b)
    (h_sup : ∀ a b,
      t (a ⊔ coprodPresentationMapInl R (pointfreeQuotStar G R) b) = t a ⊔ b) :
    t (weakEvalOpen G R) = locCptEvalOpen G R := by
  rw [← coprodPresentationMapInl_pointfreeQuotStar_locCptEvalOpen R]
  exact triquotiency_retract h_inf h_sup (locCptEvalOpen G R)

/-- A frame homomorphism `eStar : FrameHom M L` represents a *semi-open quotient* locale map
(Definition 3.14) if `eStar` admits a `sSup`-preserving left inverse `r : L → M`. -/
def IsSemiOpenQuotient {L : Type u} {M : Type v} [Order.Frame L] [Order.Frame M]
    (eStar : FrameHom M L) : Prop :=
  ∃ r : L → M, (∀ S : Set L, r (sSup S) = sSup (r '' S)) ∧ ∀ b : M, r (eStar b) = b

/-- Unfolding equation for `IsSemiOpenQuotient`. -/
theorem isSemiOpenQuotient_def {L : Type u} {M : Type v} [Order.Frame L] [Order.Frame M]
    (eStar : FrameHom M L) :
    IsSemiOpenQuotient eStar =
      (∃ r : L → M, (∀ S : Set L, r (sSup S) = sSup (r '' S)) ∧ ∀ b : M, r (eStar b) = b) := by
  dsimp [IsSemiOpenQuotient]

/-- Equivalence characterization for `IsSemiOpenQuotient`. -/
@[simp, grind =] theorem isSemiOpenQuotient_iff {L : Type u} {M : Type v}
    [Order.Frame L] [Order.Frame M] {eStar : FrameHom M L} :
    IsSemiOpenQuotient eStar ↔
      ∃ r : L → M, (∀ S : Set L, r (sSup S) = sSup (r '' S)) ∧ ∀ b : M, r (eStar b) = b :=
  Iff.rfl

/-- Any frame homomorphism section `sStar` of `eStar` exhibits `eStar` as a semi-open quotient. -/
theorem isSemiOpenQuotient_of_section {L : Type u} {M : Type v} [Order.Frame L] [Order.Frame M]
    {eStar : FrameHom M L} {sStar : FrameHom L M}
    (hsec : sStar.comp eStar = FrameHom.id M) :
    IsSemiOpenQuotient eStar :=
  ⟨sStar, fun S ↦ map_sSup sStar S, fun b ↦ DFunLike.congr_fun hsec b⟩

/-- **Semi-Open Quotient from Machine Space Implies Local Compactness** (Proposition 3.15):
if there is a semi-open quotient frame homomorphism
`eStar : FrameHom (Opens (Topology.WithScott L)) (MachineSpaceOpens G)` where
`L := Order.FramePresentation G R`, then `Order.IsContinuousPreorder L`. -/
theorem isContinuousPreorder_of_semiOpenQuotient_machineSpace {G : Type u}
    (R : Set (Order.FreeFrame G × Order.FreeFrame G))
    (eStar : FrameHom (Opens (Topology.WithScott (Order.FramePresentation G R)))
      (MachineSpaceOpens G))
    (he : IsSemiOpenQuotient eStar) :
    Order.IsContinuousPreorder (Order.FramePresentation G R) := by
  let L := Order.FramePresentation G R
  obtain ⟨r, hr_sup, hre⟩ := he
  have hFreeCD : Order.IsCompletelyDistributive (MachineSpaceOpens G) :=
    Order.IsContinuousPreorder.isCompletelyDistributive_scottOpens (Order.FreeFrame G)
  have hLCD : Order.IsCompletelyDistributive (Opens (Topology.WithScott L)) :=
    Order.IsCompletelyDistributive.of_frameHom_suplatticeRetract eStar r hr_sup hre
  exact Order.IsContinuousPreorder.of_scottOpens_completeDistrib L

end Papers.arxiv_2209_11339
