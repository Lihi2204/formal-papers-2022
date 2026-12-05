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

public import PaperLib.Order.Frame.Point
public import PaperLib.Order.Frame.Presentation
public import PaperLib.Topology.Order.ScottExponential
public import Mathlib.Topology.ContinuousMap.T0Sierpinski

/-!
# Core Definitions for Machine Space, Box Opens, Coproduct Presentations, and Evaluation

Establishes the shared definitions and basic API for Faul and Manuell's *Machine Space I: Weak
exponentials and quantification over compact spaces* (`arXiv:2209.11339`):

1. **Sierpiński frame and space**: `SierpinskiFrame` (`Order.FreeFrame Unit`) and its canonical
   order isomorphism `sierpinskiFreeFrameOrderIso : Order.FreeFrame Unit ≃o Prop` with the
   Sierpiński space `Prop`.
2. **Idealised machines and machine space**: `IdealisedMachine G` (`Order.FreeFrame G`),
   branch synthesis `IdealisedMachine.fromBranches`, localic point acceptance
   `IdealisedMachine.haltsAt`, `MachineSpacePt G` (`Topology.WithScott (Order.FreeFrame G)`),
   `MachineSpaceOpens G` (`TopologicalSpace.Opens (MachineSpacePt G)`), basic box opens
   `boxOpen U` ($\boxtimes U$), and the robot execution model `RobotExecution G`.
3. **Coproduct presentations and evaluation opens**: the frame coproduct quotient
   `CoprodPresentation M R` representing
   $\mathcal{O}(A \times X) \cong M \oplus \langle G \mid R \rangle$,
   functoriality `freeFrameCoprodMapInl` and `coprodPresentationMapInl`, and the evaluation
   opens `freeFrameEvalOpen G` ($\mathrm{ev}^*(\top_\Sigma)$) and `weakEvalOpen G R`
   ($\widetilde{\mathrm{ev}}^*(\top_\Sigma)$).
4. **Spatial evaluation and quotient**: `spatialGeneratorEmbed`, `spatialWeakEval`, and
   `spatialMachineQuot` for topological spaces equipped with a family of generating opens.

## Main declarations

- `Papers.arxiv_2209_11339.SierpinskiFrame`,
  `Papers.arxiv_2209_11339.sierpinskiFreeFrameOrderIso`: free frame on one generator and its
  order isomorphism with `TopologicalSpace.Opens Prop` (the opens of Sierpiński space).
- `Papers.arxiv_2209_11339.IdealisedMachine`,
  `Papers.arxiv_2209_11339.IdealisedMachine.fromBranches`,
  `Papers.arxiv_2209_11339.IdealisedMachine.eq_fromBranches`,
  `Papers.arxiv_2209_11339.IdealisedMachine.haltsAt`: idealised machines as elements of
  `Order.FreeFrame G` and point acceptance.
- `Papers.arxiv_2209_11339.MachineSpacePt`, `Papers.arxiv_2209_11339.MachineSpaceOpens`,
  `Papers.arxiv_2209_11339.boxOpen`, `Papers.arxiv_2209_11339.RobotExecution`: machine space
  $\Sigma^{\Sigma^G}$, basic opens $\boxtimes U$, and the idealised robot model.
- `Papers.arxiv_2209_11339.CoprodPresentation`, `Papers.arxiv_2209_11339.coprodQuotHom`,
  `Papers.arxiv_2209_11339.CoprodPresentation.lift`,
  `Papers.arxiv_2209_11339.freeFrameCoprodMapInl`,
  `Papers.arxiv_2209_11339.coprodPresentationMapInl`,
  `Papers.arxiv_2209_11339.freeFrameEvalOpen`, `Papers.arxiv_2209_11339.weakEvalOpen`:
  point-free coproduct presentations and evaluation maps $\mathrm{ev}$, $\widetilde{\mathrm{ev}}$.
- `Papers.arxiv_2209_11339.spatialGeneratorEmbed`,
  `Papers.arxiv_2209_11339.spatialWeakEval`, `Papers.arxiv_2209_11339.spatialMachineQuot`:
  spatial generator embedding, continuous weak evaluation, and machine-space quotient map.

## Source correspondence

- `main.tex` (`arXiv:2209.11339`):
  - Section 2.2 (lines 237–245): `SierpinskiFrame`, `sierpinskiFreeFrameOrderIso`.
  - Section 3, `\label{def:machine}` (lines 279–284): `IdealisedMachine`,
    `IdealisedMachine.fromBranches`, `IdealisedMachine.eq_fromBranches`, `IdealisedMachine.haltsAt`.
  - Section 3.1, `\label{mod:bot}` (lines 300–325): `MachineSpacePt`, `MachineSpaceOpens`,
    `boxOpen`, `RobotExecution`, `RobotExecution.exists_distinct_same_machine`.
  - Section 3.1, `\label{prop:weak_exponential}` setup (lines 328–362): `CoprodPresentation`,
    `coprodQuotHom`, `freeFrameEvalOpen`, `weakEvalOpen`.
  - Section 3.2.1 (lines 428–483): `spatialGeneratorEmbed`, `spatialWeakEval`,
    `spatialMachineQuot`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_11339

open Order Topology TopologicalSpace

universe u v w

/-! ### Sierpiński frame and space -/

/-- The Sierpiński frame $\mathcal{O}\Sigma$, defined as the free frame on a single generator. -/
abbrev SierpinskiFrame : Type := Order.FreeFrame Unit

private lemma finset_unit_eq_empty_or_univ (F : Finset Unit) : F = ∅ ∨ F = Finset.univ := by
  by_cases h : () ∈ F
  · right
    ext u
    cases u
    simp [h]
  · left
    ext u
    cases u
    simp [h]

private noncomputable def sierpinskiFrameToOpens :
    FrameHom (Order.FreeFrame Unit) (TopologicalSpace.Opens Prop) :=
  Order.FreeFrame.lift fun _ ↦ ⟨{True}, isOpen_singleton_true⟩

private noncomputable def sierpinskiOpensToFrame :
    TopologicalSpace.Opens Prop →o Order.FreeFrame Unit where
  toFun V := by
    classical
    exact if False ∈ V then ⊤ else if True ∈ V then Order.FreeFrame.of () else ⊥
  monotone' V₁ V₂ hV := by
    classical
    dsimp only
    by_cases hF₁ : False ∈ V₁
    · simp [hF₁, hV hF₁]
    · by_cases hF₂ : False ∈ V₂
      · simp [hF₁, hF₂]
      · by_cases hT₁ : True ∈ V₁
        · simp [hF₁, hF₂, hT₁, hV hT₁]
        · by_cases hT₂ : True ∈ V₂ <;> simp [hF₁, hF₂, hT₁, hT₂]

private lemma mem_finset_inf_opens_iff {X α : Type*} [TopologicalSpace X]
    (F : Finset α) (g : α → Opens X) (x : X) :
    x ∈ F.inf g ↔ ∀ a ∈ F, x ∈ g a := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a s _ ih => simp [Finset.inf_insert, ih]

private lemma false_mem_sierpinskiFrameToOpens_iff (U : Order.FreeFrame Unit) :
    False ∈ sierpinskiFrameToOpens U ↔ (∅ : Finset Unit) ∈ U := by
  dsimp [sierpinskiFrameToOpens]
  rw [Order.FreeFrame.lift_apply, Opens.mem_iSup]
  simp only [Opens.mem_iSup, exists_prop]
  constructor
  · rintro ⟨F, hFU, hF⟩
    rcases finset_unit_eq_empty_or_univ F with rfl | rfl
    · exact hFU
    · rw [mem_finset_inf_opens_iff] at hF
      have h1 := hF () (Finset.mem_univ ())
      simp at h1
  · intro h0U
    refine ⟨∅, h0U, ?_⟩
    simp

private lemma true_mem_sierpinskiFrameToOpens_iff (U : Order.FreeFrame Unit) :
    True ∈ sierpinskiFrameToOpens U ↔ (Finset.univ : Finset Unit) ∈ U := by
  dsimp [sierpinskiFrameToOpens]
  rw [Order.FreeFrame.lift_apply, Opens.mem_iSup]
  simp only [Opens.mem_iSup, exists_prop]
  constructor
  · rintro ⟨F, hFU, _⟩
    exact U.mem_of_subset hFU (Finset.subset_univ F)
  · intro huU
    refine ⟨Finset.univ, huU, ?_⟩
    rw [mem_finset_inf_opens_iff]
    intro u _
    cases u
    simp

private lemma sierpinskiOpensToFrame_apply (V : TopologicalSpace.Opens Prop) :
    sierpinskiOpensToFrame V =
      @ite _ (False ∈ V) (Classical.propDecidable _) ⊤
        (@ite _ (True ∈ V) (Classical.propDecidable _) (Order.FreeFrame.of ()) ⊥) := by
  dsimp [sierpinskiOpensToFrame]; rfl

/-- Canonical order isomorphism identifying `Order.FreeFrame Unit` with
`TopologicalSpace.Opens Prop` (the frame of opens of Sierpiński space). -/
noncomputable def sierpinskiFreeFrameOrderIso :
    Order.FreeFrame Unit ≃o TopologicalSpace.Opens Prop :=
  OrderIso.ofHomInv (sierpinskiFrameToOpens : Order.FreeFrame Unit →o TopologicalSpace.Opens Prop)
    sierpinskiOpensToFrame
    (by
      refine OrderHom.ext _ _ (funext fun V ↦ ?_)
      ext p
      change p ∈ sierpinskiFrameToOpens (sierpinskiOpensToFrame V) ↔ p ∈ V
      rw [sierpinskiOpensToFrame_apply]
      dsimp [sierpinskiFrameToOpens]
      by_cases hF : False ∈ V
      · simp only [hF, ↓reduceIte, map_top, Opens.mem_top, true_iff]
        have hp : False ≤ p := fun h ↦ False.elim h
        exact (Topology.IsScott.isUpperSet_of_isOpen (D := Set.univ) V.isOpen) hp hF
      · simp only [hF, ↓reduceIte]
        by_cases hT : True ∈ V
        · simp only [hT, ↓reduceIte, Order.FreeFrame.lift_of, Opens.mem_mk, Set.mem_singleton_iff]
          refine ⟨fun hp ↦ hp ▸ hT, fun hpV ↦ propext ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩⟩
          by_cases hp : p
          · exact hp
          · have hpeq : p = False := propext ⟨hp, False.elim⟩
            exact False.elim (hF (hpeq ▸ hpV))
        · simp only [hT, ↓reduceIte, map_bot, Opens.mem_bot, false_iff]
          intro hpV
          by_cases hp : p
          · have hpeq : p = True := propext ⟨fun _ ↦ trivial, fun _ ↦ hp⟩
            exact hT (hpeq ▸ hpV)
          · have hpeq : p = False := propext ⟨hp, False.elim⟩
            exact hF (hpeq ▸ hpV))
    (by
      refine OrderHom.ext _ _ (funext fun U ↦ ?_)
      ext x
      change x ∈ sierpinskiOpensToFrame (sierpinskiFrameToOpens U) ↔ x ∈ U
      rw [sierpinskiOpensToFrame_apply, false_mem_sierpinskiFrameToOpens_iff,
        true_mem_sierpinskiFrameToOpens_iff]
      rcases finset_unit_eq_empty_or_univ x with rfl | rfl
      · by_cases h0U : (∅ : Finset Unit) ∈ U
        · simp only [h0U, ↓reduceIte, Order.FreeFrame.mem_top]
        · by_cases huU : (Finset.univ : Finset Unit) ∈ U <;>
            simp only [h0U, huU, ↓reduceIte, Order.FreeFrame.mem_of_iff, Finset.notMem_empty,
              Order.FreeFrame.not_mem_bot]
      · have h1 : (Finset.univ : Finset Unit) = {()} := rfl
        by_cases h0U : (∅ : Finset Unit) ∈ U
        · have huU : (Finset.univ : Finset Unit) ∈ U := U.mem_of_subset h0U (Finset.subset_univ ∅)
          simp only [h0U, ↓reduceIte, Order.FreeFrame.mem_top, huU]
        · by_cases huU : (Finset.univ : Finset Unit) ∈ U
          · simp only [h0U, huU, ↓reduceIte, Order.FreeFrame.mem_of_iff]
            rw [h1]; simp
          · simp only [h0U, huU, ↓reduceIte, Order.FreeFrame.not_mem_bot])

/-- Pointwise evaluation of `sierpinskiFreeFrameOrderIso` on `Order.FreeFrame.of ()`. -/
@[simp] theorem sierpinskiFreeFrameOrderIso_of :
    sierpinskiFreeFrameOrderIso (Order.FreeFrame.of ()) = ⟨{True}, isOpen_singleton_true⟩ := by
  dsimp [sierpinskiFreeFrameOrderIso, sierpinskiFrameToOpens]
  exact Order.FreeFrame.lift_of _ ()

/-! ### Idealised machines and machine space -/

/-- An idealised machine over a space presented with generators `G` is an element of the free
frame `Order.FreeFrame G`, representing a formal join of finite formal meets of generators. -/
abbrev IdealisedMachine (G : Type u) : Type u := Order.FreeFrame G

namespace IdealisedMachine

/-- Construct an idealised machine $\bigvee_{i \in \iota} \bigwedge_{g \in J_i} g$ from an
indexed family of finite branches `J : ι → Finset G`. -/
def fromBranches {G : Type u} {ι : Sort*} (J : ι → Finset G) : IdealisedMachine G :=
  ⨆ i, Order.FreeFrame.principal (J i)

/-- Unfolding equation for `IdealisedMachine.fromBranches`. -/
theorem fromBranches_def {G : Type u} {ι : Sort*} (J : ι → Finset G) :
    fromBranches J = ⨆ i, Order.FreeFrame.principal (J i) := by
  dsimp [fromBranches]

/-- Membership characterization for `IdealisedMachine.fromBranches`. -/
@[simp, grind =] theorem mem_fromBranches_iff {G : Type u} {ι : Sort*} (J : ι → Finset G)
    (F : Finset G) : F ∈ fromBranches J ↔ ∃ i, J i ⊆ F := by
  simp [fromBranches_def]

/-- Every idealised machine `m : IdealisedMachine G` decomposes as a join of finite meets of
generators `⨆ F ∈ m, F.inf Order.FreeFrame.of`. -/
theorem eq_fromBranches {G : Type u} (m : IdealisedMachine G) :
    m = ⨆ F ∈ (m : Set (Finset G)), F.inf Order.FreeFrame.of := by
  calc m = sSup (Order.FreeFrame.principal '' (m : Set (Finset G))) :=
        Order.FreeFrame.eq_sSup_principal m
    _ = ⨆ F ∈ (m : Set (Finset G)), Order.FreeFrame.principal F := sSup_image
    _ = ⨆ F ∈ (m : Set (Finset G)), F.inf Order.FreeFrame.of := by
        refine iSup_congr fun F ↦ iSup_congr fun _ ↦ ?_
        exact Order.FreeFrame.principal_eq_finset_inf F

/-- A machine `m : IdealisedMachine G` halts on a localic point
`x : Locale.PT (FramePresentation G R)` iff `x` evaluates the image of `m` in
`FramePresentation G R` to `True`. -/
def haltsAt {G : Type u} (R : Set (Order.FreeFrame G × Order.FreeFrame G))
    (m : IdealisedMachine G) (x : Locale.PT (Order.FramePresentation G R)) : Prop :=
  x (Order.FramePresentation.quotHom G R m)

/-- Unfolding equation for `IdealisedMachine.haltsAt`. -/
theorem haltsAt_def {G : Type u} (R : Set (Order.FreeFrame G × Order.FreeFrame G))
    (m : IdealisedMachine G) (x : Locale.PT (Order.FramePresentation G R)) :
    m.haltsAt R x = x (Order.FramePresentation.quotHom G R m) := by
  dsimp [haltsAt]

private lemma finset_inf_prop_iff {α : Type*} (F : Finset α) (p : α → Prop) :
    F.inf p ↔ ∀ a ∈ F, p a := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a s _ ih => simp [Finset.inf_insert, ih]

/-- A machine `m` halts at `x` iff there exists a finite branch `F ∈ m` such that `x` accepts
every generator `g ∈ F`. -/
@[simp, grind =] theorem haltsAt_iff {G : Type u} (R : Set (Order.FreeFrame G × Order.FreeFrame G))
    (m : IdealisedMachine G) (x : Locale.PT (Order.FramePresentation G R)) :
    m.haltsAt R x ↔ ∃ F ∈ m, ∀ g ∈ F, x (Order.FramePresentation.of g) := by
  rw [haltsAt_def]
  conv_lhs => rw [Order.FreeFrame.eq_sSup_principal m]
  rw [map_sSup, map_sSup, sSup_Prop_eq]
  simp only [Set.mem_image, SetLike.mem_coe, exists_exists_and_eq_and]
  refine exists_congr fun F ↦ and_congr_right fun _ ↦ ?_
  rw [Order.FreeFrame.principal_eq_finset_inf, map_finset_inf, map_finset_inf]
  have hof : (⇑x ∘ ⇑(Order.FramePresentation.quotHom G R) ∘ Order.FreeFrame.of) =
      fun g ↦ x (Order.FramePresentation.of g) :=
    funext fun g ↦ by simp [Order.FramePresentation.of_def]
  rw [hof]
  exact finset_inf_prop_iff F _

end IdealisedMachine

/-- The underlying topological space of points of machine space $\Sigma^{\Sigma^G}$, equipped
with the Scott topology on `Order.FreeFrame G`. -/
abbrev MachineSpacePt (G : Type u) : Type u := Topology.WithScott (Order.FreeFrame G)

/-- The frame of opens $\mathcal{O}(\Sigma^{\Sigma^G})$ of machine space. -/
abbrev MachineSpaceOpens (G : Type u) : Type u := TopologicalSpace.Opens (MachineSpacePt G)

/-- The basic open $\boxtimes U \in \mathcal{O}(\Sigma^{\Sigma^G})$ for `U : Set G`, consisting of
machines having at least one finite branch contained in `U`. -/
def boxOpen {G : Type u} (U : Set G) : MachineSpaceOpens G where
  carrier := {m : MachineSpacePt G |
    ∃ F ∈ Topology.WithScott.ofScott m, (F : Set G) ⊆ U}
  is_open' := by
    rw [Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := Set.univ),
      dirSupInaccOn_univ]
    refine ⟨?_, ?_⟩
    · rintro m₁ m₂ h₁₂ ⟨F, hFm₁, hFU⟩
      exact ⟨F, h₁₂ hFm₁, hFU⟩
    · rintro D _ _ m hDlub ⟨F, hFm, hFU⟩
      have hDlub' : IsLUB (Topology.WithScott.ofScott '' D) (Topology.WithScott.ofScott m) := by
        refine ⟨?_, fun B hB ↦ hDlub.2 fun d hdD ↦ hB ⟨d, hdD, rfl⟩⟩
        rintro _ ⟨d, hdD, rfl⟩
        exact hDlub.1 hdD
      have hm_eq : Topology.WithScott.ofScott m = sSup (Topology.WithScott.ofScott '' D) :=
        hDlub'.unique (isLUB_sSup _)
      rw [hm_eq, Order.FreeFrame.mem_sSup] at hFm
      obtain ⟨_, ⟨d, hdD, rfl⟩, hFd⟩ := hFm
      exact ⟨d, hdD, F, hFd, hFU⟩

/-- Unfolding equation for `boxOpen`. -/
theorem boxOpen_def {G : Type u} (U : Set G) :
    (boxOpen U : Set (MachineSpacePt G)) =
      {m : MachineSpacePt G | ∃ F ∈ Topology.WithScott.ofScott m, (F : Set G) ⊆ U} := by
  dsimp [boxOpen]

/-- Membership characterization for `boxOpen U`. -/
@[simp, grind =] theorem mem_boxOpen_iff {G : Type u} (U : Set G) (m : MachineSpacePt G) :
    m ∈ boxOpen U ↔ ∃ F ∈ Topology.WithScott.ofScott m, (F : Set G) ⊆ U := by
  rw [← SetLike.mem_coe, boxOpen_def]; rfl

/-- Membership in `boxOpen (F : Set G)` for a finite set `F : Finset G` is equivalent to `F ∈ m`. -/
theorem mem_boxOpen_finset_iff {G : Type u} (F : Finset G) (m : IdealisedMachine G) :
    Topology.WithScott.toScott m ∈ boxOpen (F : Set G) ↔ F ∈ m := by
  rw [mem_boxOpen_iff]
  simp only [Topology.WithScott.ofScott_toScott, Finset.coe_subset]
  exact ⟨fun ⟨F', hF'm, hsub⟩ ↦ m.mem_of_subset hF'm hsub, fun hFm ↦ ⟨F, hFm, Finset.Subset.refl F⟩⟩

/-- `boxOpen` is monotone with respect to subset inclusion. -/
theorem boxOpen_mono {G : Type u} {U V : Set G} (hUV : U ⊆ V) :
    boxOpen U ≤ boxOpen V := by
  rintro m ⟨F, hFm, hFU⟩
  exact ⟨F, hFm, hFU.trans hUV⟩

/-- `boxOpen Set.univ` contains every machine having at least one branch (`∅ ∉ m` iff `m = ⊥`). -/
theorem mem_boxOpen_univ_iff {G : Type u} (m : MachineSpacePt G) :
    m ∈ boxOpen (Set.univ : Set G) ↔ Topology.WithScott.ofScott m ≠ ⊥ := by
  rw [mem_boxOpen_iff]
  refine ⟨fun ⟨F, hFm, _⟩ hbot ↦ Order.FreeFrame.not_mem_bot F (hbot ▸ hFm), fun hne ↦ ?_⟩
  by_contra! hall
  apply hne
  ext F
  simp only [Order.FreeFrame.not_mem_bot, iff_false]
  exact fun hFm ↦ hall F hFm (Set.subset_univ _)

/-- `boxOpen ∅` consists of machines containing the empty branch `∅` (i.e. `m = ⊤`). -/
theorem mem_boxOpen_empty_iff {G : Type u} (m : MachineSpacePt G) :
    m ∈ boxOpen (∅ : Set G) ↔ Topology.WithScott.ofScott m = ⊤ := by
  rw [mem_boxOpen_iff]
  refine ⟨fun ⟨F, hFm, hFsub⟩ ↦ ?_, fun htop ↦ ⟨∅, htop ▸ Order.FreeFrame.mem_top ∅, by simp⟩⟩
  have hF0 : F = ∅ := Finset.coe_eq_empty.mp (Set.eq_empty_of_subset hFsub rfl)
  subst hF0
  ext F'
  simp only [Order.FreeFrame.mem_top, iff_true]
  exact (Topology.WithScott.ofScott m).mem_of_subset hFm (Finset.empty_subset F')

/-- `boxOpen` maps intersections inside binary meets: `boxOpen (U ∩ V) ≤ boxOpen U ⊓ boxOpen V`. -/
theorem boxOpen_inter_le {G : Type u} (U V : Set G) :
    boxOpen (U ∩ V) ≤ boxOpen U ⊓ boxOpen V :=
  le_inf (boxOpen_mono Set.inter_subset_left) (boxOpen_mono Set.inter_subset_right)

/-- `boxOpen` preserves directed unions of subsets. -/
theorem boxOpen_iUnion_of_directed {G : Type u} {ι : Sort*} [Nonempty ι] (U : ι → Set G)
    (hdir : Directed (· ⊆ ·) U) :
    boxOpen (⋃ i, U i) = ⨆ i, boxOpen (U i) := by
  have hex : ∀ F : Finset G, (F : Set G) ⊆ ⋃ i, U i → ∃ i, (F : Set G) ⊆ U i := by
    classical
    intro F
    induction F using Finset.induction_on with
    | empty =>
      intro _
      obtain ⟨i₀⟩ := ‹Nonempty ι›
      exact ⟨i₀, by simp⟩
    | @insert a s _ ih =>
      intro hFU
      have ha : a ∈ ⋃ i, U i := hFU (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
      rw [Set.mem_iUnion] at ha
      obtain ⟨i₁, hai₁⟩ := ha
      obtain ⟨i₂, hsi₂⟩ := ih (fun x hx ↦ hFU (Finset.mem_coe.mpr
        (Finset.mem_insert_of_mem (Finset.mem_coe.mp hx))))
      obtain ⟨i, hi₁, hi₂⟩ := hdir i₁ i₂
      refine ⟨i, ?_⟩
      rw [Finset.coe_insert, Set.insert_subset_iff]
      exact ⟨hi₁ hai₁, hsi₂.trans hi₂⟩
  refine le_antisymm ?_ (iSup_le fun i ↦ boxOpen_mono (Set.subset_iUnion U i))
  rintro m ⟨F, hFm, hFU⟩
  rw [Opens.mem_iSup]
  obtain ⟨i, hFi⟩ := hex F hFU
  exact ⟨i, F, hFm, hFi⟩

/-! ### Idealised robot execution model -/

/-- A staged mobile robot execution over generators `G`, visiting a finite group `branches i` of
generators at each stage `i : ℕ`. -/
structure RobotExecution (G : Type u) where
  /-- Finite group of generators tested in parallel at stage `i`. -/
  branches : ℕ → Finset G

namespace RobotExecution

/-- The idealised machine instantiated by a robot execution. -/
def toMachine {G : Type u} (r : RobotExecution G) : IdealisedMachine G :=
  IdealisedMachine.fromBranches r.branches

/-- Membership of `toMachine r` in `boxOpen U` depends only on the realized machine
`toMachine r`. -/
theorem mem_boxOpen_toMachine_iff {G : Type u} (r : RobotExecution G) (U : Set G) :
    Topology.WithScott.toScott r.toMachine ∈ boxOpen U ↔
      ∃ i : ℕ, (r.branches i : Set G) ⊆ U := by
  rw [mem_boxOpen_iff]
  simp only [Topology.WithScott.ofScott_toScott, toMachine, IdealisedMachine.mem_fromBranches_iff]
  exact ⟨fun ⟨F, ⟨i, hiF⟩, hFU⟩ ↦ ⟨i, (Finset.coe_subset.mpr hiF).trans hFU⟩,
    fun ⟨i, hiU⟩ ↦ ⟨r.branches i, ⟨i, Finset.Subset.refl _⟩, hiU⟩⟩

/-- Permuting or surjectively reindexing stages preserves the induced `IdealisedMachine`. -/
theorem toMachine_reindex {G : Type u} (r : RobotExecution G) {σ : ℕ → ℕ}
    (hσ : Function.Surjective σ) :
    (⟨fun i ↦ r.branches (σ i)⟩ : RobotExecution G).toMachine = r.toMachine := by
  ext F
  simp only [toMachine, IdealisedMachine.mem_fromBranches_iff]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨σ i, hi⟩, fun ⟨j, hj⟩ ↦ let ⟨i, hi⟩ := hσ j; ⟨i, hi ▸ hj⟩⟩

/-- Non-extensionality witness: two distinct robot schedules on `Bool` (visiting `{true}` before
`{false}` vs `{false}` before `{true}` and repeating `{true}`) realize the exact same
`IdealisedMachine Bool`. -/
theorem exists_distinct_same_machine :
    ∃ r₁ r₂ : RobotExecution Bool, r₁ ≠ r₂ ∧ r₁.toMachine = r₂.toMachine := by
  let r₁ : RobotExecution Bool := ⟨fun i ↦ if i = 0 then {true} else {false}⟩
  let r₂ : RobotExecution Bool :=
    ⟨fun i ↦ if i = 0 then {false} else if i = 1 then {true} else {true}⟩
  refine ⟨r₁, r₂, ?_, ?_⟩
  · intro h
    have h0 : r₁.branches 0 = r₂.branches 0 := congrFun (congrArg RobotExecution.branches h) 0
    simp [r₁, r₂] at h0
  · ext F
    simp only [toMachine, IdealisedMachine.mem_fromBranches_iff, r₁, r₂]
    constructor
    · rintro ⟨i, hi⟩
      by_cases hi0 : i = 0
      · subst hi0; simp only [ite_true] at hi; exact ⟨1, by simp [hi]⟩
      · simp only [hi0, ite_false] at hi; exact ⟨0, by simp [hi]⟩
    · rintro ⟨i, hi⟩
      by_cases hi0 : i = 0
      · subst hi0; simp only [ite_true] at hi; exact ⟨1, by simp [hi]⟩
      · simp only [hi0, ite_false] at hi
        split_ifs at hi
        · exact ⟨0, by simp [hi]⟩
        · exact ⟨0, by simp [hi]⟩

end RobotExecution

/-! ### Coproduct presentations and evaluation opens -/

/-- Congruence generators in `Order.FreeFrameCoprod M G` identifying `inr p.1` and `inr p.2` for
every defining relation `p ∈ R`. -/
def coprodPresentationRel (M : Type u) [Order.Frame M] {G : Type v}
    (R : Set (Order.FreeFrame G × Order.FreeFrame G)) :
    Set (Order.FreeFrameCoprod M G × Order.FreeFrameCoprod M G) :=
  {q | ∃ p ∈ R, q = (Order.FreeFrameCoprod.inr p.1, Order.FreeFrameCoprod.inr p.2)}

/-- Frame coproduct $M \oplus \langle G \mid R \rangle$, realized as the quotient of
`Order.FreeFrameCoprod M G` by the frame congruence generated by `coprodPresentationRel M R`. -/
abbrev CoprodPresentation (M : Type u) [Order.Frame M] {G : Type v}
    (R : Set (Order.FreeFrame G × Order.FreeFrame G)) : Type (max u v) :=
  (Order.FrameCon.generate (coprodPresentationRel M R)).Quotient

/-- Canonical surjective quotient homomorphism
`Order.FreeFrameCoprod M G → CoprodPresentation M R`. -/
noncomputable def coprodQuotHom (M : Type u) [Order.Frame M] {G : Type v}
    (R : Set (Order.FreeFrame G × Order.FreeFrame G)) :
    FrameHom (Order.FreeFrameCoprod M G) (CoprodPresentation M R) :=
  (Order.FrameCon.generate (coprodPresentationRel M R)).mkHom

/-- Surjectivity of `coprodQuotHom M R`. -/
theorem coprodQuotHom_surjective (M : Type u) [Order.Frame M] {G : Type v}
    (R : Set (Order.FreeFrame G × Order.FreeFrame G)) :
    Function.Surjective (coprodQuotHom M R) :=
  Order.FrameCon.mkHom_surjective _

/-- Defining relations `p ∈ R` hold after mapping into `CoprodPresentation M R`. -/
theorem coprodQuotHom_rel_eq (M : Type u) [Order.Frame M] {G : Type v}
    (R : Set (Order.FreeFrame G × Order.FreeFrame G)) {p : Order.FreeFrame G × Order.FreeFrame G}
    (hp : p ∈ R) :
    coprodQuotHom M R (Order.FreeFrameCoprod.inr p.1) =
      coprodQuotHom M R (Order.FreeFrameCoprod.inr p.2) := by
  dsimp [coprodQuotHom]
  exact Order.FrameCon.mkHom_eq_iff.mpr
    (Order.FrameCon.rel_generate_of_mem (R := coprodPresentationRel M R) ⟨p, hp, rfl⟩)

namespace CoprodPresentation

/-- Left coproduct injection `M → CoprodPresentation M R`. -/
noncomputable def inl {M : Type u} [Order.Frame M] {G : Type v}
    (R : Set (Order.FreeFrame G × Order.FreeFrame G)) :
    FrameHom M (CoprodPresentation M R) :=
  (coprodQuotHom M R).comp Order.FreeFrameCoprod.inl

/-- Pointwise evaluation of `CoprodPresentation.inl`. -/
theorem inl_apply {M : Type u} [Order.Frame M] {G : Type v}
    (R : Set (Order.FreeFrame G × Order.FreeFrame G)) (a : M) :
    inl R a = coprodQuotHom M R (Order.FreeFrameCoprod.inl a) := by
  dsimp [inl]

/-- Right coproduct injection `FramePresentation G R → CoprodPresentation M R`. -/
noncomputable def inr (M : Type u) [Order.Frame M] {G : Type v}
    (R : Set (Order.FreeFrame G × Order.FreeFrame G)) :
    FrameHom (Order.FramePresentation G R) (CoprodPresentation M R) :=
  Order.FramePresentation.lift
    (fun g ↦ coprodQuotHom M R (Order.FreeFrameCoprod.inr (Order.FreeFrame.of g)))
    (fun p hp ↦ by
      have hcomp :
          Order.FreeFrame.lift (fun g ↦ coprodQuotHom M R
            (Order.FreeFrameCoprod.inr (Order.FreeFrame.of g))) =
          (coprodQuotHom M R).comp Order.FreeFrameCoprod.inr :=
        Order.FreeFrame.hom_ext fun g ↦ Order.FreeFrame.lift_of _ g
      rw [hcomp]
      exact coprodQuotHom_rel_eq M R hp)

/-- `CoprodPresentation.inr` commutes with the presentation quotient homomorphism. -/
@[simp] theorem inr_quotHom (M : Type u) [Order.Frame M] {G : Type v}
    (R : Set (Order.FreeFrame G × Order.FreeFrame G)) (U : Order.FreeFrame G) :
    inr M R (Order.FramePresentation.quotHom G R U) =
      coprodQuotHom M R (Order.FreeFrameCoprod.inr U) := by
  have hcomp :
      (inr M R).comp (Order.FramePresentation.quotHom G R) =
        (coprodQuotHom M R).comp Order.FreeFrameCoprod.inr := by
    refine Order.FreeFrame.hom_ext fun g ↦ ?_
    simp only [FrameHom.comp_apply, ← Order.FramePresentation.of_def]
    dsimp [inr]
    exact Order.FramePresentation.lift_of _ _ g
  exact DFunLike.congr_fun hcomp U

/-- Universal pairing out of `CoprodPresentation M R`. -/
noncomputable def lift {M : Type u} [Order.Frame M] {G : Type v}
    {R : Set (Order.FreeFrame G × Order.FreeFrame G)} {N : Type w} [Order.Frame N]
    (f : FrameHom M N) (h : FrameHom (Order.FramePresentation G R) N) :
    FrameHom (CoprodPresentation M R) N :=
  (Order.FrameCon.generate (coprodPresentationRel M R)).lift
    (Order.FreeFrameCoprod.lift f (h.comp (Order.FramePresentation.quotHom G R)))
    (fun a b hab ↦ by
      have hle : Order.FrameCon.generate (coprodPresentationRel M R) ≤
          Order.FrameCon.ker
            (Order.FreeFrameCoprod.lift f (h.comp (Order.FramePresentation.quotHom G R))) :=
        Order.FrameCon.generate_le_iff.mpr <| by
          rintro _ ⟨p, hp, rfl⟩
          refine (Order.FrameCon.ker_apply _ _ _).mpr ?_
          simp only [Order.FreeFrameCoprod.lift_inr, FrameHom.comp_apply,
            Order.FramePresentation.rel_eq hp]
      exact (Order.FrameCon.ker_apply _ a b).mp (hle a b hab))

/-- `CoprodPresentation.lift f h` restricts to `f` along `inl`. -/
@[simp] theorem lift_inl {M : Type u} [Order.Frame M] {G : Type v}
    {R : Set (Order.FreeFrame G × Order.FreeFrame G)} {N : Type w} [Order.Frame N]
    (f : FrameHom M N) (h : FrameHom (Order.FramePresentation G R) N) (a : M) :
    lift f h (inl R a) = f a := by
  have hinl : inl R a = (Order.FrameCon.generate (coprodPresentationRel M R)).mkHom
      (Order.FreeFrameCoprod.inl a) := by
    dsimp [inl, coprodQuotHom]
  rw [hinl]
  dsimp [lift]
  exact (Order.FrameCon.lift_mkHom _ _ _ (Order.FreeFrameCoprod.inl a)).trans
    (Order.FreeFrameCoprod.lift_inl f _ a)

private lemma lift_inr_quotHom {M : Type u} [Order.Frame M] {G : Type v}
    {R : Set (Order.FreeFrame G × Order.FreeFrame G)} {N : Type w} [Order.Frame N]
    (f : FrameHom M N) (h : FrameHom (Order.FramePresentation G R) N) (U : Order.FreeFrame G) :
    lift f h (inr M R (Order.FramePresentation.quotHom G R U)) =
      h (Order.FramePresentation.quotHom G R U) := by
  rw [inr_quotHom]
  dsimp [lift, coprodQuotHom]
  exact (Order.FrameCon.lift_mkHom _ _ _ (Order.FreeFrameCoprod.inr U)).trans
    (Order.FreeFrameCoprod.lift_inr f _ U)

/-- `CoprodPresentation.lift f h` restricts to `h` along `inr`. -/
@[simp] theorem lift_inr {M : Type u} [Order.Frame M] {G : Type v}
    {R : Set (Order.FreeFrame G × Order.FreeFrame G)} {N : Type w} [Order.Frame N]
    (f : FrameHom M N) (h : FrameHom (Order.FramePresentation G R) N)
    (u : Order.FramePresentation G R) :
    lift f h (inr M R u) = h u := by
  have hcomp : (lift f h).comp (inr M R) = h := by
    refine Order.FramePresentation.hom_ext fun g ↦ ?_
    simp only [FrameHom.comp_apply, Order.FramePresentation.of_def, lift_inr_quotHom]
  exact DFunLike.congr_fun hcomp u

/-- Uniqueness of frame homomorphisms out of `CoprodPresentation M R`. -/
theorem hom_ext {M : Type u} [Order.Frame M] {G : Type v}
    {R : Set (Order.FreeFrame G × Order.FreeFrame G)} {N : Type w} [Order.Frame N]
    {k₁ k₂ : FrameHom (CoprodPresentation M R) N}
    (hl : ∀ a : M, k₁ (inl R a) = k₂ (inl R a))
    (hr : ∀ u : Order.FramePresentation G R, k₁ (inr M R u) = k₂ (inr M R u)) :
    k₁ = k₂ := by
  refine Order.FrameCon.hom_ext fun φ ↦ ?_
  have hcomp : k₁.comp (coprodQuotHom M R) = k₂.comp (coprodQuotHom M R) := by
    refine Order.FreeFrameCoprod.hom_ext (fun a ↦ hl a) (fun U ↦ ?_)
    have hU := hr (Order.FramePresentation.quotHom G R U)
    rwa [inr_quotHom] at hU
  exact DFunLike.congr_fun hcomp φ

end CoprodPresentation

/-- Functorial action `φ ⊕ id` on `Order.FreeFrameCoprod`. -/
noncomputable def freeFrameCoprodMapInl {M₁ : Type u} {M₂ : Type w} {G : Type v}
    [Order.Frame M₁] [Order.Frame M₂] (φ : FrameHom M₁ M₂) :
    FrameHom (Order.FreeFrameCoprod M₁ G) (Order.FreeFrameCoprod M₂ G) :=
  Order.FreeFrameCoprod.lift (Order.FreeFrameCoprod.inl.comp φ) Order.FreeFrameCoprod.inr

/-- Pointwise evaluation formula for `freeFrameCoprodMapInl`. -/
@[simp, grind =] theorem freeFrameCoprodMapInl_apply {M₁ : Type u} {M₂ : Type w} {G : Type v}
    [Order.Frame M₁] [Order.Frame M₂] (φ : FrameHom M₁ M₂)
    (ψ : Order.FreeFrameCoprod M₁ G) (F' : Finset G) :
    freeFrameCoprodMapInl φ ψ F' = φ (ψ F') := by
  dsimp [freeFrameCoprodMapInl]
  rw [Order.FreeFrameCoprod.lift_apply, Order.FreeFrameCoprod.iSup_apply]
  refine le_antisymm (iSup_le fun F ↦ ?_) ?_
  · simp only [Order.FreeFrameCoprod.inf_apply, FrameHom.comp_apply,
      Order.FreeFrameCoprod.inl_apply]
    by_cases hFF' : F ⊆ F'
    · rw [Order.FreeFrameCoprod.inr_apply_of_mem
          ((Order.FreeFrame.mem_principal_iff F F').mpr hFF'), inf_top_eq]
      exact OrderHomClass.mono φ (ψ.monotone hFF')
    · rw [Order.FreeFrameCoprod.inr_apply_of_notMem
          (fun hm ↦ hFF' ((Order.FreeFrame.mem_principal_iff F F').mp hm)), inf_bot_eq]
      exact bot_le
  · have h1 :
        (Order.FreeFrameCoprod.inl (G := G) (φ (ψ F')) ⊓
          Order.FreeFrameCoprod.inr (L := M₂) (Order.FreeFrame.principal F')) F' = φ (ψ F') := by
      simp [Order.FreeFrameCoprod.inr_apply_of_mem]
    exact h1 ▸ le_iSup (fun F : Finset G ↦
      (Order.FreeFrameCoprod.inl (G := G) (φ (ψ F)) ⊓
        Order.FreeFrameCoprod.inr (L := M₂) (Order.FreeFrame.principal F)) F') F'

/-- Functorial action `φ ⊕ id` on `CoprodPresentation`. -/
noncomputable def coprodPresentationMapInl {M₁ : Type u} {M₂ : Type w} {G : Type v}
    [Order.Frame M₁] [Order.Frame M₂] (R : Set (Order.FreeFrame G × Order.FreeFrame G))
    (φ : FrameHom M₁ M₂) :
    FrameHom (CoprodPresentation M₁ R) (CoprodPresentation M₂ R) :=
  CoprodPresentation.lift ((CoprodPresentation.inl R).comp φ) (CoprodPresentation.inr M₂ R)

/-- `coprodPresentationMapInl R φ` commutes with `coprodQuotHom`. -/
@[simp] theorem coprodPresentationMapInl_quotHom {M₁ : Type u} {M₂ : Type w} {G : Type v}
    [Order.Frame M₁] [Order.Frame M₂] (R : Set (Order.FreeFrame G × Order.FreeFrame G))
    (φ : FrameHom M₁ M₂) (ψ : Order.FreeFrameCoprod M₁ G) :
    coprodPresentationMapInl R φ (coprodQuotHom M₁ R ψ) =
      coprodQuotHom M₂ R (freeFrameCoprodMapInl φ ψ) := by
  have hcomp :
      (coprodPresentationMapInl R φ).comp (coprodQuotHom M₁ R) =
        (coprodQuotHom M₂ R).comp (freeFrameCoprodMapInl φ) := by
    refine Order.FreeFrameCoprod.hom_ext (fun a ↦ ?_) (fun U ↦ ?_)
    · change coprodPresentationMapInl R φ (CoprodPresentation.inl R a) =
        coprodQuotHom M₂ R (freeFrameCoprodMapInl φ (Order.FreeFrameCoprod.inl a))
      dsimp [coprodPresentationMapInl, freeFrameCoprodMapInl]
      rw [CoprodPresentation.lift_inl, Order.FreeFrameCoprod.lift_inl]
      rfl
    · change coprodPresentationMapInl R φ (coprodQuotHom M₁ R (Order.FreeFrameCoprod.inr U)) =
        coprodQuotHom M₂ R (freeFrameCoprodMapInl φ (Order.FreeFrameCoprod.inr U))
      rw [← CoprodPresentation.inr_quotHom]
      dsimp [coprodPresentationMapInl, freeFrameCoprodMapInl]
      rw [CoprodPresentation.lift_inr, Order.FreeFrameCoprod.lift_inr,
        CoprodPresentation.inr_quotHom]
  exact DFunLike.congr_fun hcomp ψ

/-- The canonical evaluation open $\mathrm{ev}^*(\top_\Sigma)$ in
`Order.FreeFrameCoprod (MachineSpaceOpens G) G`. -/
def freeFrameEvalOpen (G : Type u) : Order.FreeFrameCoprod (MachineSpaceOpens G) G where
  toFun F := boxOpen (F : Set G)
  monotone' _ _ hsub := boxOpen_mono (Finset.coe_subset.mpr hsub)

/-- Pointwise evaluation of `freeFrameEvalOpen`. -/
@[simp, grind =] theorem freeFrameEvalOpen_apply (G : Type u) (F : Finset G) :
    freeFrameEvalOpen G F = boxOpen (F : Set G) := by
  dsimp [freeFrameEvalOpen]; rfl

/-- The weak evaluation open $\widetilde{\mathrm{ev}}^*(\top_\Sigma)$ in
`CoprodPresentation (MachineSpaceOpens G) R`. -/
noncomputable def weakEvalOpen (G : Type u)
    (R : Set (Order.FreeFrame G × Order.FreeFrame G)) :
    CoprodPresentation (MachineSpaceOpens G) R :=
  coprodQuotHom (MachineSpaceOpens G) R (freeFrameEvalOpen G)

/-- Unfolding equation for `weakEvalOpen`. -/
theorem weakEvalOpen_def (G : Type u)
    (R : Set (Order.FreeFrame G × Order.FreeFrame G)) :
    weakEvalOpen G R = coprodQuotHom (MachineSpaceOpens G) R (freeFrameEvalOpen G) := by
  dsimp [weakEvalOpen]

/-! ### Spatial generator embedding, weak evaluation, and machine quotient -/

/-- Canonical embedding $i_X : X \to \Sigma^G$ induced by a family of generating opens
`g : G → Opens X`, sending `x ↦ {a : G | x ∈ g a}`. -/
def spatialGeneratorEmbed {X : Type u} [TopologicalSpace X] {G : Type v}
    (g : G → Opens X) (x : X) : Topology.WithScott (Set G) :=
  Topology.WithScott.toScott {a : G | x ∈ g a}

/-- Continuity of `spatialGeneratorEmbed g : X → WithScott (Set G)`. -/
theorem continuous_spatialGeneratorEmbed {X : Type u} [TopologicalSpace X] {G : Type v}
    (g : G → Opens X) : Continuous (spatialGeneratorEmbed g) := by
  rw [continuous_def]
  intro V hVopen
  obtain ⟨U, hUeq⟩ := (Order.powersetScottOpensOrderIso G).surjective ⟨V, hVopen⟩
  have hV_eq : V = (Order.powersetScottOpensOrderIso G U : Set (Topology.WithScott (Set G))) :=
    congrArg SetLike.coe hUeq.symm
  rw [hV_eq]
  have hpre : spatialGeneratorEmbed g ⁻¹'
      (Order.powersetScottOpensOrderIso G U : Set (Topology.WithScott (Set G))) =
      ⋃ (F : Finset G) (_ : OrderDual.toDual F ∈ U), ⋂ a ∈ F, (g a : Set X) := by
    ext x
    simp only [Set.mem_preimage, SetLike.mem_coe, Order.powersetScottOpensOrderIso_apply,
      spatialGeneratorEmbed, Topology.WithScott.ofScott_toScott, Set.mem_iUnion, Set.mem_iInter,
      exists_prop]
    refine ⟨fun ⟨F, hFU, hFsub⟩ ↦ ⟨F, hFU, fun a haF ↦ hFsub (Finset.mem_coe.mpr haF)⟩, ?_⟩
    rintro ⟨F, hFU, hxF⟩
    exact ⟨F, hFU, fun a haF ↦ hxF a (Finset.mem_coe.mp haF)⟩
  rw [hpre]
  exact isOpen_iUnion fun F ↦ isOpen_iUnion fun _ ↦
    (F.finite_toSet.isOpen_biInter fun a _ ↦ (g a).isOpen)

/-- Point-set weak evaluation map $\widetilde{\mathrm{ev}} : \Sigma^{\Sigma^G} \times X \to \Sigma$,
returning `True` iff $i_X(x) \in \Phi_G(m)$. -/
def spatialWeakEval {X : Type u} [TopologicalSpace X] {G : Type v}
    (g : G → Opens X) (p : MachineSpacePt G × X) : Prop :=
  spatialGeneratorEmbed g p.2 ∈ Order.powersetScottOpensOrderIso G (Topology.WithScott.ofScott p.1)

/-- Evaluation characterization of `spatialWeakEval`. -/
@[simp, grind =] theorem spatialWeakEval_apply {X : Type u} [TopologicalSpace X] {G : Type v}
    (g : G → Opens X) (m : MachineSpacePt G) (x : X) :
    spatialWeakEval g (m, x) ↔
      ∃ F ∈ Topology.WithScott.ofScott m, ∀ a ∈ F, x ∈ g a := by
  rw [spatialWeakEval, Order.powersetScottOpensOrderIso_apply]
  refine exists_congr fun F ↦ and_congr_right fun _ ↦ ?_
  exact ⟨fun h a haF ↦ h (Finset.mem_coe.mpr haF), fun h a haF ↦ h a (Finset.mem_coe.mp haF)⟩

/-- Continuity of `spatialWeakEval g : MachineSpacePt G × X → Prop` (with Sierpiński topology on
`Prop`). -/
theorem continuous_spatialWeakEval {X : Type u} [TopologicalSpace X] {G : Type v}
    (g : G → Opens X) : Continuous (spatialWeakEval g) := by
  have hopen : IsOpen {p : MachineSpacePt G × X | spatialWeakEval g p} := by
    have heq : {p : MachineSpacePt G × X | spatialWeakEval g p} =
        ⋃ F : Finset G, (boxOpen (F : Set G) : Set (MachineSpacePt G)) ×ˢ
          (⋂ a ∈ F, (g a : Set X)) := by
      ext ⟨m, x⟩
      simp only [Set.mem_ofPred_eq, spatialWeakEval_apply, Set.mem_iUnion, Set.mem_prod,
        SetLike.mem_coe, Set.mem_iInter]
      refine exists_congr fun F ↦ and_congr_left fun _ ↦ ?_
      have hm : m = Topology.WithScott.toScott (Topology.WithScott.ofScott m) := rfl
      conv_rhs => rw [hm]
      exact (mem_boxOpen_finset_iff F (Topology.WithScott.ofScott m)).symm
    rw [heq]
    exact isOpen_iUnion fun F ↦ (boxOpen (F : Set G)).isOpen.prod
      (F.finite_toSet.isOpen_biInter fun a _ ↦ (g a).isOpen)
  exact isOpen_iff_continuous_mem.mp hopen

/-- Point-set quotient map $\overline{q} : \Sigma^{\Sigma^G} \to \mathcal{O} X$ sending a machine
`m : MachineSpacePt G` to `Order.FreeFrame.lift g m` in `Topology.WithScott (Opens X)`. -/
def spatialMachineQuot {X : Type u} [TopologicalSpace X] {G : Type v}
    (g : G → Opens X) (m : MachineSpacePt G) : Topology.WithScott (Opens X) :=
  Topology.WithScott.toScott (Order.FreeFrame.lift g (Topology.WithScott.ofScott m))

/-- Evaluation characterization of `spatialMachineQuot`. -/
@[simp, grind =] theorem spatialMachineQuot_apply {X : Type u} [TopologicalSpace X] {G : Type v}
    (g : G → Opens X) (m : MachineSpacePt G) :
    Topology.WithScott.ofScott (spatialMachineQuot g m) =
      Order.FreeFrame.lift g (Topology.WithScott.ofScott m) := by
  dsimp [spatialMachineQuot]

/-- Continuity of `spatialMachineQuot g : MachineSpacePt G → Topology.WithScott (Opens X)`. -/
theorem continuous_spatialMachineQuot {X : Type u} [TopologicalSpace X] {G : Type v}
    (g : G → Opens X) : Continuous (spatialMachineQuot g) := by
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
    exact OrderHomClass.mono (Order.FreeFrame.lift g) (hDlub.1 hmD)
  · have hsup : Topology.WithScott.ofScott (spatialMachineQuot g u) =
        sSup (Topology.WithScott.ofScott '' (spatialMachineQuot g '' D)) := by
      rw [spatialMachineQuot_apply, hu_eq, map_sSup]
      refine le_antisymm (sSup_le ?_) (sSup_le ?_)
      · rintro _ ⟨_, ⟨y, hyD, rfl⟩, rfl⟩
        rw [← spatialMachineQuot_apply g y]
        exact le_sSup (Set.mem_image_of_mem _ (Set.mem_image_of_mem _ hyD))
      · rintro _ ⟨_, ⟨y, hyD, rfl⟩, rfl⟩
        rw [spatialMachineQuot_apply]
        exact le_sSup (Set.mem_image_of_mem _ (Set.mem_image_of_mem _ hyD))
    change Topology.WithScott.ofScott (spatialMachineQuot g u) ≤ Topology.WithScott.ofScott B
    rw [hsup]
    exact sSup_le fun _ ⟨_, ⟨y, hyD, rfl⟩, hEq⟩ ↦ hEq ▸ hB ⟨y, hyD, rfl⟩

/-- Pointwise compatibility between `spatialWeakEval` and `spatialMachineQuot`:
$\widetilde{\mathrm{ev}}(m, x) \iff x \in \overline{q}(m)$. -/
theorem spatialWeakEval_iff_mem_spatialMachineQuot {X : Type u} [TopologicalSpace X] {G : Type v}
    (g : G → Opens X) (m : MachineSpacePt G) (x : X) :
    spatialWeakEval g (m, x) ↔ x ∈ Topology.WithScott.ofScott (spatialMachineQuot g m) := by
  rw [spatialWeakEval_apply, spatialMachineQuot_apply, Order.FreeFrame.lift_apply]
  simp only [Opens.mem_iSup, exists_prop]
  refine exists_congr fun F ↦ and_congr_right fun _ ↦ ?_
  exact (mem_finset_inf_opens_iff F g x).symm

end Papers.arxiv_2209_11339
