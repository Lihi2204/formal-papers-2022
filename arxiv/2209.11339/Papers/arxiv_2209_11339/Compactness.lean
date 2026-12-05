module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter F. Faul, Graham Manuell, "Machine
   Space I: Weak exponentials and quantification over compact spaces", arXiv:2209.11339v6,
   https://arxiv.org/abs/2209.11339, DOI: https://doi.org/10.46298/lmcs-22(2:2)2026. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_11339.Defs
public import Mathlib.Topology.Order.IsLUB

/-!
# Compactness, Universal Quantification, Cover Opens, and Domain Embeddings

Formalizes Section 4.1–4.3 (general theory) of Faul and Manuell's *Machine Space I: Weak
exponentials and quantification over compact spaces* (`arXiv:2209.11339v6`) under standard Lean
axioms:

1. **Universal quantification algorithm (Algorithm 1) & correctness (Theorem 4.1)**:
   `IsFiniteCover`, `algUniversalHalts`, `coversPresentation`,
   `coversPresentation_iff_forall_haltsAt`, and `algorithm_correctness`.
2. **Cover opens (Corollary 4.6), compact sublocales, and Hofmann–Mislove converse (Section 4.2)**:
   `coversOpen`, `mem_coversOpen_iff_general`, `mem_coversOpen_iff_of_compact`, `sublocaleRel`,
   `sublocalePresentationOrderIso`, `sublocale_mem_coversOpen_iff`, and
   `isCompactElement_top_of_isOpen_covers`.
3. **Closed dcpo domain embeddings and factored algorithm (Section 4.3)**:
   `ClosedScottSubdcpo`, `domainQuot`, `domainSection`, `factoredAlgUniversalHalts`,
   `factored_algorithm_correctness`, and `factoredAlgUniversalHalts_iff_forall_pt`.

## Main declarations

- `Papers.arxiv_2209_11339.IsFiniteCover`, `Papers.arxiv_2209_11339.algUniversalHalts`,
  `Papers.arxiv_2209_11339.coversPresentation`,
  `Papers.arxiv_2209_11339.coversPresentation_iff_forall_haltsAt`,
  `Papers.arxiv_2209_11339.algorithm_correctness`.
- `Papers.arxiv_2209_11339.coversOpen`,
  `Papers.arxiv_2209_11339.mem_coversOpen_iff_general`,
  `Papers.arxiv_2209_11339.mem_coversOpen_iff_of_compact`,
  `Papers.arxiv_2209_11339.sublocaleRel`,
  `Papers.arxiv_2209_11339.sublocalePresentationOrderIso`,
  `Papers.arxiv_2209_11339.sublocale_mem_coversOpen_iff`,
  `Papers.arxiv_2209_11339.isCompactElement_top_of_isOpen_covers`.
- `Papers.arxiv_2209_11339.ClosedScottSubdcpo`, `Papers.arxiv_2209_11339.domainQuot`,
  `Papers.arxiv_2209_11339.domainSection`,
  `Papers.arxiv_2209_11339.factoredAlgUniversalHalts`,
  `Papers.arxiv_2209_11339.factored_algorithm_correctness`,
  `Papers.arxiv_2209_11339.factoredAlgUniversalHalts_iff_forall_pt`.

## Source correspondence

- `main.tex` (`arXiv:2209.11339v6`):
  - Section 4.1, Algorithm 1 (`alg:compactness`) & Theorem 4.1 (`thm:algorithm_correctness`):
    `IsFiniteCover`, `algUniversalHalts`, `coversPresentation`,
    `coversPresentation_iff_forall_haltsAt`, `algorithm_correctness`.
  - Section 4.2, Corollary 4.6 (`thm:open_of_covers`) & Hofmann–Mislove converse:
    `coversOpen`, `mem_coversOpen_iff_general`, `mem_coversOpen_iff_of_compact`, `sublocaleRel`,
    `sublocalePresentationOrderIso`, `sublocale_mem_coversOpen_iff`,
    `isCompactElement_top_of_isOpen_covers`.
  - Section 4.3 (`sec:dcpo`):
    `ClosedScottSubdcpo`, `domainQuot`, `domainSection`, `factoredAlgUniversalHalts`,
    `factored_algorithm_correctness`, `factoredAlgUniversalHalts_iff_forall_pt`.
-/

public section

namespace Papers.arxiv_2209_11339

open Order Topology TopologicalSpace

universe u v

/-- Surjectivity of `Order.FramePresentation.quotHom G R`. -/
theorem quotHom_surjective (G : Type u) (R : Set (Order.FreeFrame G × Order.FreeFrame G)) :
    Function.Surjective (Order.FramePresentation.quotHom G R) := by
  let q := Order.FramePresentation.quotHom G R
  let K := Set.range q
  let cl : CompleteLattice K :=
    { le := fun a b ↦ a.1 ≤ b.1, lt := fun a b ↦ a.1 < b.1,
      le_refl := fun _ ↦ le_rfl, le_trans := fun _ _ _ h1 h2 ↦ h1.trans h2,
      lt_iff_le_not_ge := fun _ _ ↦ lt_iff_le_not_ge,
      le_antisymm := fun _ _ h1 h2 ↦ Subtype.ext (le_antisymm h1 h2),
      sup := fun a b ↦ ⟨a.1 ⊔ b.1, by
        rcases a.2 with ⟨U, hU⟩; rcases b.2 with ⟨V, hV⟩; exact ⟨U ⊔ V, by rw [map_sup, hU, hV]⟩⟩,
      le_sup_left := fun _ _ ↦ le_sup_left, le_sup_right := fun _ _ ↦ le_sup_right,
      sup_le := fun _ _ _ h1 h2 ↦ sup_le h1 h2,
      inf := fun a b ↦ ⟨a.1 ⊓ b.1, by
        rcases a.2 with ⟨U, hU⟩; rcases b.2 with ⟨V, hV⟩; exact ⟨U ⊓ V, by rw [map_inf, hU, hV]⟩⟩,
      inf_le_left := fun _ _ ↦ inf_le_left, inf_le_right := fun _ _ ↦ inf_le_right,
      le_inf := fun _ _ _ h1 h2 ↦ le_inf h1 h2,
      sSup := fun S ↦ ⟨sSup (Subtype.val '' S), by
        choose f hf using fun x : S ↦ x.1.2
        refine ⟨⨆ x : S, f x, ?_⟩
        rw [map_iSup]
        refine le_antisymm (iSup_le fun x ↦ (hf x).le.trans (le_sSup ⟨x.1, x.2, rfl⟩))
          (sSup_le fun z hz ↦ ?_)
        obtain ⟨x, hxS, rfl⟩ := hz
        exact (hf ⟨x, hxS⟩).symm.le.trans (le_iSup (fun y : S ↦ q (f y)) ⟨x, hxS⟩)⟩,
      isLUB_sSup := fun S ↦
        ⟨fun x hx ↦ le_sSup (α := Order.FramePresentation G R) ⟨x, hx, rfl⟩,
         fun _ hb ↦ sSup_le (α := Order.FramePresentation G R)
           (fun z hz ↦ by obtain ⟨x, hx, rfl⟩ := hz; exact hb hx)⟩,
      sInf := fun S ↦ ⟨sSup {x : Order.FramePresentation G R |
          ∃ (_ : x ∈ K), ∀ y ∈ S, x ≤ y.1}, by
        let T : Set K := {y : K | ∀ z ∈ S, y ≤ z}
        choose f hf using fun x : T ↦ x.1.2
        have heq : {x : Order.FramePresentation G R | ∃ (_ : x ∈ K), ∀ y ∈ S, x ≤ y.1} =
            Set.range (fun x : T ↦ x.1.1) := by
          apply Set.ext; intro x
          exact ⟨fun ⟨hxK, hxS⟩ ↦ ⟨⟨⟨x, hxK⟩, fun y hyS ↦ hxS y hyS⟩, rfl⟩,
            fun ⟨⟨⟨y, hyK⟩, hyS⟩, hyx⟩ ↦ hyx ▸ ⟨hyK, fun z hzS ↦ hyS z hzS⟩⟩
        exact ⟨⨆ x : T, f x, by rw [map_iSup, heq]; congr 1; funext x; exact hf x⟩⟩,
      isGLB_sInf := fun S ↦
        ⟨fun x hx ↦ sSup_le (α := Order.FramePresentation G R)
           (fun z hz ↦ by obtain ⟨_, hS⟩ := hz; exact hS x hx),
         fun b hb ↦ le_sSup (α := Order.FramePresentation G R) ⟨b.2, fun _ hyS ↦ hb hyS⟩⟩,
      top := ⟨⊤, ⟨⊤, map_top q⟩⟩, le_top := fun _ ↦ le_top,
      bot := ⟨⊥, ⟨⊥, map_bot q⟩⟩, bot_le := fun _ ↦ bot_le }
  let instF : Order.Frame K :=
    @Order.Frame.ofMinimalAxioms K cl
      { inf_sSup_le_iSup_inf := fun a S ↦ by
          change a.1 ⊓ sSup (Subtype.val '' S) ≤ (⨆ b ∈ S, a ⊓ b).1
          rw [inf_sSup_eq]
          refine iSup₂_le fun y ⟨b, hbS, hby⟩ ↦ ?_
          rw [← hby]
          exact le_iSup₂ (f := fun b' (_ : b' ∈ S) ↦ a ⊓ b') b hbS }
  let incl : @FrameHom K (Order.FramePresentation G R) instF.toCompleteLattice _ :=
    { toFun := Subtype.val, map_inf' := fun _ _ ↦ rfl, map_top' := rfl,
      map_sSup' := fun _ ↦ rfl }
  let gmap : G → K :=
    fun g ↦ ⟨Order.FramePresentation.of g, Order.FreeFrame.of g,
      (Order.FramePresentation.of_def g).symm⟩
  have hlift : Order.FreeFrame.lift (fun g ↦ Order.FramePresentation.of (R := R) g) =
      Order.FramePresentation.quotHom G R :=
    Order.FreeFrame.hom_ext fun g ↦ by rw [Order.FreeFrame.lift_of, Order.FramePresentation.of_def]
  have hcomp : @FrameHom.comp (Order.FreeFrame G) K (Order.FramePresentation G R)
      _ instF.toCompleteLattice _ incl (@Order.FreeFrame.lift G K instF gmap) =
      Order.FreeFrame.lift (fun g ↦ Order.FramePresentation.of g) :=
    Order.FreeFrame.hom_ext fun g ↦ by
      rw [FrameHom.comp_apply, @Order.FreeFrame.lift_of G K instF, Order.FreeFrame.lift_of]; rfl
  have hrel : ∀ p ∈ R,
      (@Order.FreeFrame.lift G K instF gmap p.1) = (@Order.FreeFrame.lift G K instF gmap p.2) := by
    intro p hp
    refine Subtype.ext ?_
    change (@FrameHom.comp (Order.FreeFrame G) K (Order.FramePresentation G R)
      _ instF.toCompleteLattice _ incl (@Order.FreeFrame.lift G K instF gmap)) p.1 =
      (@FrameHom.comp (Order.FreeFrame G) K (Order.FramePresentation G R)
      _ instF.toCompleteLattice _ incl (@Order.FreeFrame.lift G K instF gmap)) p.2
    rw [hcomp, hlift]
    exact Order.FramePresentation.rel_eq hp
  let retract : @FrameHom (Order.FramePresentation G R) K _ instF.toCompleteLattice :=
    @Order.FramePresentation.lift G R K instF gmap hrel
  have hid : @FrameHom.comp (Order.FramePresentation G R) K (Order.FramePresentation G R)
      _ instF.toCompleteLattice _ incl retract = FrameHom.id _ :=
    Order.FramePresentation.hom_ext fun g ↦ by
      rw [FrameHom.comp_apply, FrameHom.id_apply]
      change (retract (Order.FramePresentation.of g)).1 = Order.FramePresentation.of g
      dsimp [retract]; rw [@Order.FramePresentation.lift_of G R K instF]
  intro s
  have hs : (retract s).1 = s := DFunLike.congr_fun hid s
  obtain ⟨U, hU⟩ := (retract s).2
  exact ⟨U, hU.trans hs⟩

private lemma orderIso_isLUB_image {α β : Type*} [Preorder α] [Preorder β] (e : α ≃o β)
    {S : Set α} {u : α} (hu : IsLUB S u) : IsLUB (e '' S) (e u) :=
  ⟨by rintro _ ⟨s, hsS, rfl⟩; exact e.monotone (hu.1 hsS),
   fun b hb ↦ (e.monotone (hu.2 fun s hsS ↦ e.map_rel_iff.mp
     ((e.apply_symm_apply b).symm ▸ hb ⟨s, hsS, rfl⟩))).trans (e.apply_symm_apply b).le⟩

/-! ### Section 4.1: Universal quantification algorithm and correctness -/

/-- A finite collection `S : Finset (Finset G)` of finite generator branches is a finite cover
with respect to presentation relations `R` iff $\bigvee_{F \in S} \bigwedge_{g \in F} g = \top$ in
`Order.FramePresentation G R`. -/
def IsFiniteCover {G : Type u} (R : Set (Order.FreeFrame G × Order.FreeFrame G))
    (S : Finset (Finset G)) : Prop :=
  Order.FramePresentation.quotHom G R (⨆ F ∈ S, Order.FreeFrame.principal F) = ⊤

/-- Unfolding equation for `IsFiniteCover`. -/
theorem isFiniteCover_def {G : Type u} (R : Set (Order.FreeFrame G × Order.FreeFrame G))
    (S : Finset (Finset G)) :
    IsFiniteCover R S =
      (Order.FramePresentation.quotHom G R (⨆ F ∈ S, Order.FreeFrame.principal F) = ⊤) := by
  dsimp [IsFiniteCover]

/-- Characterization of `IsFiniteCover`. -/
@[simp, grind =] theorem isFiniteCover_iff {G : Type u}
    (R : Set (Order.FreeFrame G × Order.FreeFrame G)) (S : Finset (Finset G)) :
    IsFiniteCover R S ↔
      Order.FramePresentation.quotHom G R (⨆ F ∈ S, Order.FreeFrame.principal F) = ⊤ := by
  dsimp [IsFiniteCover]; exact Iff.rfl

/-- Halting predicate for Algorithm 1 on `m : MachineSpacePt G`: there exists a finite formal
cover `S : Finset (Finset G)` such that `m ∈ boxOpen (F : Set G)` for every `F ∈ S`. -/
def algUniversalHalts {G : Type u} (R : Set (Order.FreeFrame G × Order.FreeFrame G))
    (m : MachineSpacePt G) : Prop :=
  ∃ S : Finset (Finset G), IsFiniteCover R S ∧ ∀ F ∈ S, m ∈ boxOpen (F : Set G)

/-- Unfolding equation for `algUniversalHalts`. -/
theorem algUniversalHalts_def {G : Type u} (R : Set (Order.FreeFrame G × Order.FreeFrame G))
    (m : MachineSpacePt G) :
    algUniversalHalts R m =
      (∃ S : Finset (Finset G), IsFiniteCover R S ∧ ∀ F ∈ S, m ∈ boxOpen (F : Set G)) := by
  dsimp [algUniversalHalts]

/-- Characterization of `algUniversalHalts`. -/
@[simp, grind =] theorem algUniversalHalts_iff {G : Type u}
    (R : Set (Order.FreeFrame G × Order.FreeFrame G)) (m : MachineSpacePt G) :
    algUniversalHalts R m ↔
      ∃ S : Finset (Finset G), IsFiniteCover R S ∧ ∀ F ∈ S, m ∈ boxOpen (F : Set G) := by
  dsimp [algUniversalHalts]; exact Iff.rfl

/-- On `m : IdealisedMachine G`, Algorithm 1 halts iff some finite formal cover has all branches
in `m`. -/
theorem algUniversalHalts_toScott_iff {G : Type u}
    (R : Set (Order.FreeFrame G × Order.FreeFrame G)) (m : IdealisedMachine G) :
    algUniversalHalts R (Topology.WithScott.toScott m) ↔
      ∃ S : Finset (Finset G), IsFiniteCover R S ∧ ∀ F ∈ S, F ∈ m := by
  simp only [algUniversalHalts_iff, mem_boxOpen_finset_iff]

/-- Presentation-level cover condition: `m : IdealisedMachine G` covers `⟨G | R⟩` iff its image
under `Order.FramePresentation.quotHom G R` is `⊤`. -/
def coversPresentation {G : Type u} (R : Set (Order.FreeFrame G × Order.FreeFrame G))
    (m : IdealisedMachine G) : Prop :=
  Order.FramePresentation.quotHom G R m = ⊤

/-- Unfolding equation for `coversPresentation`. -/
theorem coversPresentation_def {G : Type u} (R : Set (Order.FreeFrame G × Order.FreeFrame G))
    (m : IdealisedMachine G) :
    coversPresentation R m = (Order.FramePresentation.quotHom G R m = ⊤) := by
  dsimp [coversPresentation]

/-- Characterization of `coversPresentation`. -/
@[simp, grind =] theorem coversPresentation_iff {G : Type u}
    (R : Set (Order.FreeFrame G × Order.FreeFrame G)) (m : IdealisedMachine G) :
    coversPresentation R m ↔ Order.FramePresentation.quotHom G R m = ⊤ := by
  dsimp [coversPresentation]; exact Iff.rfl

/-- When `Order.FramePresentation G R` is spatial, `coversPresentation R m` holds iff `m` halts on
every localic point `x : Locale.PT (Order.FramePresentation G R)`. -/
theorem coversPresentation_iff_forall_haltsAt {G : Type u}
    (R : Set (Order.FreeFrame G × Order.FreeFrame G))
    [Order.IsSpatial (Order.FramePresentation G R)]
    (m : IdealisedMachine G) :
    coversPresentation R m ↔ ∀ x : Locale.PT (Order.FramePresentation G R), m.haltsAt R x := by
  rw [coversPresentation_iff]
  refine ⟨fun htop x ↦ ?_, fun hall ↦ top_unique (Order.IsSpatial.le_of_forall_pt fun x _ ↦ ?_)⟩
  · rw [IdealisedMachine.haltsAt_def, htop, map_top]; trivial
  · have hx := hall x; rwa [IdealisedMachine.haltsAt_def] at hx

/-- **Correctness of the universal quantification algorithm**: if `⟨G | R⟩` is compact
(`IsCompactElement (⊤ : Order.FramePresentation G R)`), then Algorithm 1 halts on `toScott m` iff
`m` covers the locale presented by `⟨G | R⟩`. -/
theorem algorithm_correctness {G : Type u} {R : Set (Order.FreeFrame G × Order.FreeFrame G)}
    (hcomp : IsCompactElement (⊤ : Order.FramePresentation G R)) (m : IdealisedMachine G) :
    algUniversalHalts R (Topology.WithScott.toScott m) ↔ coversPresentation R m := by
  classical
  let q := Order.FramePresentation.quotHom G R
  rw [algUniversalHalts_toScott_iff, coversPresentation_iff]
  refine ⟨fun ⟨S, hcov, hSm⟩ ↦ top_unique (hcov.symm.trans_le (OrderHomClass.mono q
    (iSup₂_le fun F hFS ↦ Order.FreeFrame.principal_le_iff.mpr (hSm F hFS)))), fun hqm ↦ ?_⟩
  let ℱ : Set (Order.FramePresentation G R) :=
    q '' (Order.FreeFrame.principal '' (m : Set (Finset G)))
  have hsup : sSup ℱ = ⊤ := by
    dsimp [ℱ]; rw [← map_sSup q, ← Order.FreeFrame.eq_sSup_principal m]; exact hqm
  obtain ⟨T, hTℱ, htopT⟩ := hcomp.exists_le_finsetSup_of_le_isLUB (isLUB_sSup ℱ) (hsup ▸ le_rfl)
  have hex : ∀ x ∈ T, ∃ F ∈ m, q (Order.FreeFrame.principal F) = x := fun x hxT ↦ by
    obtain ⟨_, ⟨F, hFm, rfl⟩, rfl⟩ := hTℱ hxT; exact ⟨F, hFm, rfl⟩
  choose f hf_mem hf_eq using hex
  let S : Finset (Finset G) := T.attach.image fun x ↦ f x.1 x.2
  refine ⟨S, ?_, fun F hFS ↦ ?_⟩
  · rw [isFiniteCover_iff]
    refine top_unique (htopT.trans (Finset.sup_le fun x hxT ↦ ?_))
    rw [id_eq, ← hf_eq x hxT]
    exact OrderHomClass.mono q (le_iSup₂ (f := fun F (_ : F ∈ S) ↦ Order.FreeFrame.principal F)
      (f x hxT) (Finset.mem_image.mpr ⟨⟨x, hxT⟩, Finset.mem_attach T ⟨x, hxT⟩, rfl⟩))
  · obtain ⟨⟨x, hxT⟩, _, rfl⟩ := Finset.mem_image.mp hFS; exact hf_mem x hxT

/-! ### Section 4.2: Cover opens, compact sublocales, and Hofmann–Mislove converse -/

private lemma mem_biInf_finset_opens_iff {X α : Type*} [TopologicalSpace X]
    (S : Finset α) (U : α → TopologicalSpace.Opens X) (x : X) :
    x ∈ (⨅ a ∈ S, U a) ↔ ∀ a ∈ S, x ∈ U a := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a T _ ih =>
    simp only [Finset.mem_insert, iInf_or, iInf_inf_eq, Opens.mem_inf, ih, forall_eq_or_imp,
      iInf_iInf_eq_left]

/-- The open subset of machine space $\bigvee_{S \in \mathcal{C}} \bigwedge_{F \in S} \boxtimes F$
obtained by unwinding Algorithm 1 across all finite formal covers `S` of `⟨G | R⟩`. -/
def coversOpen (G : Type u) (R : Set (Order.FreeFrame G × Order.FreeFrame G)) :
    MachineSpaceOpens G :=
  ⨆ (S : Finset (Finset G)) (_ : IsFiniteCover R S), ⨅ F ∈ S, boxOpen (F : Set G)

/-- Unfolding equation for `coversOpen`. -/
theorem coversOpen_def (G : Type u) (R : Set (Order.FreeFrame G × Order.FreeFrame G)) :
    coversOpen G R =
      ⨆ (S : Finset (Finset G)) (_ : IsFiniteCover R S), ⨅ F ∈ S, boxOpen (F : Set G) := by
  dsimp [coversOpen]

/-- Membership in `coversOpen G R` characterizes halting of Algorithm 1. -/
@[simp, grind =] theorem mem_coversOpen_iff {G : Type u}
    (R : Set (Order.FreeFrame G × Order.FreeFrame G)) (m : MachineSpacePt G) :
    m ∈ coversOpen G R ↔ algUniversalHalts R m := by
  rw [coversOpen_def, Opens.mem_iSup]
  refine exists_congr fun S ↦ ?_
  rw [Opens.mem_iSup]
  exact ⟨fun ⟨hS, hm⟩ ↦ ⟨hS, (mem_biInf_finset_opens_iff S (fun F ↦ boxOpen (F : Set G)) m).mp hm⟩,
    fun ⟨hS, hm⟩ ↦ ⟨hS, (mem_biInf_finset_opens_iff S (fun F ↦ boxOpen (F : Set G)) m).mpr hm⟩⟩

/-- Without assuming compactness, `toScott m ∈ coversOpen G R` iff `m` dominates a finite formal
cover $\bigvee_{F \in S} \bigwedge_{g \in F} g$. -/
theorem mem_coversOpen_iff_general {G : Type u}
    (R : Set (Order.FreeFrame G × Order.FreeFrame G)) (m : IdealisedMachine G) :
    Topology.WithScott.toScott m ∈ coversOpen G R ↔
      ∃ S : Finset (Finset G), IsFiniteCover R S ∧ ⨆ F ∈ S, Order.FreeFrame.principal F ≤ m := by
  rw [mem_coversOpen_iff, algUniversalHalts_toScott_iff]
  refine exists_congr fun S ↦ and_congr_right fun _ ↦ ?_
  simp only [Order.FreeFrame.principal_le_iff, iSup₂_le_iff]

/-- **Corollary 4.6 (`thm:open_of_covers`)**: when `⟨G | R⟩` is compact, `coversOpen G R` consists
precisely of the machines covering `⟨G | R⟩`. -/
theorem mem_coversOpen_iff_of_compact {G : Type u}
    {R : Set (Order.FreeFrame G × Order.FreeFrame G)}
    (hcomp : IsCompactElement (⊤ : Order.FramePresentation G R)) (m : IdealisedMachine G) :
    Topology.WithScott.toScott m ∈ coversOpen G R ↔ coversPresentation R m :=
  (mem_coversOpen_iff R (Topology.WithScott.toScott m)).trans (algorithm_correctness hcomp m)

/-- Presentation relations on `Order.FreeFrame G` induced by a frame congruence
`C : Order.FrameCon (Order.FramePresentation G R)` defining a sublocale of `⟨G | R⟩`. -/
def sublocaleRel {G : Type u} (R : Set (Order.FreeFrame G × Order.FreeFrame G))
    (C : Order.FrameCon (Order.FramePresentation G R)) :
    Set (Order.FreeFrame G × Order.FreeFrame G) :=
  {p | C (Order.FramePresentation.quotHom G R p.1) (Order.FramePresentation.quotHom G R p.2)}

/-- Unfolding equation for `sublocaleRel`. -/
theorem sublocaleRel_def {G : Type u} (R : Set (Order.FreeFrame G × Order.FreeFrame G))
    (C : Order.FrameCon (Order.FramePresentation G R)) :
    sublocaleRel R C =
      {p | C (Order.FramePresentation.quotHom G R p.1)
        (Order.FramePresentation.quotHom G R p.2)} := by
  dsimp [sublocaleRel]

/-- Canonical order isomorphism identifying `Order.FramePresentation G (sublocaleRel R C)` with
the sublocale frame `C.Quotient`. -/
noncomputable def sublocalePresentationOrderIso {G : Type u}
    (R : Set (Order.FreeFrame G × Order.FreeFrame G))
    (C : Order.FrameCon (Order.FramePresentation G R)) :
    Order.FramePresentation G (sublocaleRel R C) ≃o C.Quotient := by
  have hlift_to : Order.FreeFrame.lift (fun g ↦ C.mkHom (Order.FramePresentation.of g)) =
      C.mkHom.comp (Order.FramePresentation.quotHom G R) :=
    Order.FreeFrame.hom_ext fun g ↦ by
      rw [Order.FreeFrame.lift_of, FrameHom.comp_apply, Order.FramePresentation.of_def]
  let toQuot : FrameHom (Order.FramePresentation G (sublocaleRel R C)) C.Quotient :=
    Order.FramePresentation.lift (fun g ↦ C.mkHom (Order.FramePresentation.of g)) fun p hp ↦ by
      rw [hlift_to]; exact C.mkHom_eq_iff.mpr hp
  have hlift_base :
      Order.FreeFrame.lift (fun g ↦ Order.FramePresentation.of (R := sublocaleRel R C) g) =
        Order.FramePresentation.quotHom G (sublocaleRel R C) :=
    Order.FreeFrame.hom_ext fun g ↦ by
      rw [Order.FreeFrame.lift_of, Order.FramePresentation.of_def]
  let baseHom : FrameHom (Order.FramePresentation G R)
      (Order.FramePresentation G (sublocaleRel R C)) :=
    Order.FramePresentation.lift (fun g ↦ Order.FramePresentation.of g) fun p hp ↦ by
      rw [hlift_base]; refine Order.FramePresentation.rel_eq ?_
      change C (Order.FramePresentation.quotHom G R p.1) (Order.FramePresentation.quotHom G R p.2)
      rw [Order.FramePresentation.rel_eq hp]
  have hbase_quot : ∀ W, baseHom (Order.FramePresentation.quotHom G R W) =
      Order.FramePresentation.quotHom G (sublocaleRel R C) W := fun W ↦ by
    dsimp [baseHom]
    rw [Order.FramePresentation.lift_quotHom]
    exact DFunLike.congr_fun hlift_base W
  let fromQuot : FrameHom C.Quotient (Order.FramePresentation G (sublocaleRel R C)) :=
    C.lift baseHom fun a b hab ↦ by
      obtain ⟨U, rfl⟩ := quotHom_surjective G R a
      obtain ⟨V, rfl⟩ := quotHom_surjective G R b
      rw [hbase_quot U, hbase_quot V]
      exact Order.FramePresentation.rel_eq (p := (U, V)) hab
  have hleft_hom : fromQuot.comp toQuot = FrameHom.id _ :=
    Order.FramePresentation.hom_ext fun g ↦ by
      rw [FrameHom.comp_apply, FrameHom.id_apply]
      dsimp [toQuot]; rw [Order.FramePresentation.lift_of]
      dsimp [fromQuot]; rw [C.lift_mkHom]
      dsimp [baseHom]; rw [Order.FramePresentation.lift_of]
  have hleft : ∀ x, fromQuot (toQuot x) = x := fun x ↦ DFunLike.congr_fun hleft_hom x
  have hright_hom : toQuot.comp fromQuot = FrameHom.id _ :=
    C.hom_ext fun u ↦ by
      obtain ⟨U, rfl⟩ := quotHom_surjective G R u
      rw [FrameHom.comp_apply, FrameHom.id_apply, C.lift_mkHom, hbase_quot U]
      dsimp [toQuot]; rw [Order.FramePresentation.lift_quotHom]; exact DFunLike.congr_fun hlift_to U
  have hright : ∀ q, toQuot (fromQuot q) = q := fun q ↦ DFunLike.congr_fun hright_hom q
  exact
    { toFun := toQuot, invFun := fromQuot, left_inv := hleft, right_inv := hright,
      map_rel_iff' := fun {a b} ↦
        ⟨fun h ↦ by
           have h' := OrderHomClass.mono fromQuot h
           change fromQuot (toQuot a) ≤ fromQuot (toQuot b) at h'
           rwa [hleft a, hleft b] at h',
         fun h ↦ OrderHomClass.mono toQuot h⟩ }

/-- Generalization of Corollary 4.6 to any compact sublocale defined by a frame congruence
`C : Order.FrameCon (Order.FramePresentation G R)`: `toScott m ∈ coversOpen G (sublocaleRel R C)`
iff `m` maps to `⊤` in `C.Quotient`. -/
theorem sublocale_mem_coversOpen_iff {G : Type u}
    {R : Set (Order.FreeFrame G × Order.FreeFrame G)}
    {C : Order.FrameCon (Order.FramePresentation G R)}
    (hcomp : IsCompactElement (⊤ : C.Quotient)) (m : IdealisedMachine G) :
    Topology.WithScott.toScott m ∈ coversOpen G (sublocaleRel R C) ↔
      C.mkHom (Order.FramePresentation.quotHom G R m) = ⊤ := by
  let e := sublocalePresentationOrderIso R C
  have htop_e : e ⊤ = ⊤ := map_top e
  have hcomp' : IsCompactElement (⊤ : Order.FramePresentation G (sublocaleRel R C)) := by
    intro 𝒮 u h𝒮ne h𝒮dir h𝒮lub htu
    have hdir' : DirectedOn (· ≤ ·) (e '' 𝒮) := by
      rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩
      obtain ⟨s, hs𝒮, h1, h2⟩ := h𝒮dir s₁ hs₁ s₂ hs₂
      exact ⟨e s, ⟨s, hs𝒮, rfl⟩, e.monotone h1, e.monotone h2⟩
    obtain ⟨_, ⟨s, hs𝒮, rfl⟩, hty⟩ :=
      hcomp (e '' 𝒮) (e u) (h𝒮ne.image e) hdir' (orderIso_isLUB_image e h𝒮lub)
        (htop_e ▸ e.monotone htu)
    exact ⟨s, hs𝒮, e.map_rel_iff.mp (htop_e.symm ▸ hty)⟩
  rw [mem_coversOpen_iff_of_compact hcomp' m, coversPresentation_iff]
  have hlift : Order.FreeFrame.lift (fun g ↦ C.mkHom (Order.FramePresentation.of g)) =
      C.mkHom.comp (Order.FramePresentation.quotHom G R) :=
    Order.FreeFrame.hom_ext fun g ↦ by
      rw [Order.FreeFrame.lift_of, FrameHom.comp_apply, Order.FramePresentation.of_def]
  have he_apply : ∀ x, e x = Order.FramePresentation.lift
      (fun g ↦ C.mkHom (Order.FramePresentation.of g))
      (fun p hp ↦ by rw [hlift]; exact C.mkHom_eq_iff.mpr hp) x := fun _ ↦ rfl
  have he_quot : e (Order.FramePresentation.quotHom G (sublocaleRel R C) m) =
      C.mkHom (Order.FramePresentation.quotHom G R m) := by
    rw [he_apply, Order.FramePresentation.lift_quotHom, hlift, FrameHom.comp_apply]
  rw [← he_quot]
  exact ⟨fun h ↦ h ▸ htop_e, fun h ↦ e.injective (h.trans htop_e.symm)⟩

/-- **Hofmann–Mislove converse (Section 4.2)**: if the set of covering machines of `⟨G | R⟩` is
Scott-open in `MachineSpacePt G`, then `⊤` is compact in `Order.FramePresentation G R`. -/
theorem isCompactElement_top_of_isOpen_covers {G : Type u}
    {R : Set (Order.FreeFrame G × Order.FreeFrame G)}
    (hopen : IsOpen {m : MachineSpacePt G | coversPresentation R (Topology.WithScott.ofScott m)}) :
    IsCompactElement (⊤ : Order.FramePresentation G R) := by
  intro 𝒮 u h𝒮ne h𝒮dir h𝒮lub htu
  let D₀ : Set (Order.FreeFrame G) :=
    {U : Order.FreeFrame G | ∃ s ∈ 𝒮, Order.FramePresentation.quotHom G R U ≤ s}
  have hD₀ne : D₀.Nonempty := by obtain ⟨s₀, hs₀⟩ := h𝒮ne; exact ⟨⊥, s₀, hs₀, by simp⟩
  have hD₀dir : DirectedOn (· ≤ ·) D₀ := by
    rintro U₁ ⟨s₁, hs₁, hU₁⟩ U₂ ⟨s₂, hs₂, hU₂⟩
    obtain ⟨s, hs𝒮, hs₁s, hs₂s⟩ := h𝒮dir s₁ hs₁ s₂ hs₂
    exact ⟨U₁ ⊔ U₂, ⟨s, hs𝒮, by rw [map_sup]; exact sup_le (hU₁.trans hs₁s) (hU₂.trans hs₂s)⟩,
      le_sup_left, le_sup_right⟩
  have hqsup : Order.FramePresentation.quotHom G R (sSup D₀) = ⊤ := by
    refine top_unique (htu.trans (h𝒮lub.2 fun s hs𝒮 ↦ ?_))
    obtain ⟨U, hUs⟩ := quotHom_surjective G R s
    rw [← hUs, map_sSup]; exact le_sSup ⟨U, ⟨s, hs𝒮, hUs.le⟩, rfl⟩
  have hVboth :=
    (Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := Set.univ)).mp hopen
  obtain ⟨_, ⟨U, ⟨s, hs𝒮, hUs⟩, rfl⟩, hUcov⟩ := (dirSupInaccOn_univ.mp hVboth.2)
    (hD₀ne.image _) (directedOn_image.mpr hD₀dir)
    ⟨by rintro _ ⟨U, hUD₀, rfl⟩; exact (le_sSup hUD₀ : U ≤ sSup D₀),
     fun b hb ↦ (sSup_le fun U hUD₀ ↦ hb ⟨U, hUD₀, rfl⟩ : sSup D₀ ≤ Topology.WithScott.ofScott b)⟩
    hqsup
  have hUcov' : coversPresentation R U := hUcov
  rw [coversPresentation_iff] at hUcov'
  exact ⟨s, hs𝒮, hUcov' ▸ hUs⟩

/-! ### Section 4.3: Closed dcpo domain embeddings and factored algorithm -/

/-- Subtype of a Scott-closed subset `A : Set (Topology.WithScott (Set G))`. -/
abbrev ClosedScottSubdcpo {G : Type u} (A : Set (Topology.WithScott (Set G))) : Type u :=
  {x : Topology.WithScott (Set G) // x ∈ A}

private def closedScottSubdcpoOrderIso {G : Type u} (A : Set (Topology.WithScott (Set G))) :
    ClosedScottSubdcpo A ≃o
      {S : Set G // Topology.WithScott.ofScott S ∈ Topology.WithScott.ofScott '' A} where
  toFun y := ⟨Topology.WithScott.ofScott y.1, ⟨y.1, y.2, rfl⟩⟩
  invFun z := ⟨Topology.WithScott.toScott z.1, by obtain ⟨x, hxA, hxz⟩ := z.2; exact hxz ▸ hxA⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_rel_iff' := Iff.rfl

private lemma isClosed_preimage_ofScott_image {G : Type u}
    {A : Set (Topology.WithScott (Set G))} (hA : IsClosed A) :
    IsClosed (Topology.WithScott.ofScott ⁻¹' (Topology.WithScott.ofScott '' A)) := by
  convert hA using 1; ext x; simp

private lemma orderIso_wayBelow_iff {α β : Type*} [Preorder α] [Preorder β] (e : α ≃o β)
    {a b : α} : WayBelow (e a) (e b) ↔ WayBelow a b := by
  refine ⟨fun h D u hne hdir hlub hbu ↦ ?_, fun h D u hne hdir hlub hbu ↦ ?_⟩
  · have hdir' : DirectedOn (· ≤ ·) (e '' D) := by
      rintro _ ⟨d₁, hd₁, rfl⟩ _ ⟨d₂, hd₂, rfl⟩
      obtain ⟨d, hd, h1, h2⟩ := hdir d₁ hd₁ d₂ hd₂
      exact ⟨e d, ⟨d, hd, rfl⟩, e.monotone h1, e.monotone h2⟩
    obtain ⟨_, ⟨d, hdD, rfl⟩, had⟩ :=
      h (e u) (hne.image e) hdir' (orderIso_isLUB_image e hlub) (e.monotone hbu)
    exact ⟨d, hdD, e.map_rel_iff.mp had⟩
  · have hdir' : DirectedOn (· ≤ ·) (e.symm '' D) := by
      rintro _ ⟨d₁, hd₁, rfl⟩ _ ⟨d₂, hd₂, rfl⟩
      obtain ⟨d, hd, h1, h2⟩ := hdir d₁ hd₁ d₂ hd₂
      exact ⟨e.symm d, ⟨d, hd, rfl⟩, e.symm.monotone h1, e.symm.monotone h2⟩
    have hbu' : b ≤ e.symm u := (e.symm_apply_apply b) ▸ e.symm.monotone hbu
    obtain ⟨_, ⟨d, hdD, rfl⟩, had⟩ :=
      h (e.symm u) (hne.image e.symm) hdir' (orderIso_isLUB_image e.symm hlub) hbu'
    have had' : a ≤ e.symm d := (e.symm_apply_apply a) ▸ had
    have head : e a ≤ d := (e.apply_symm_apply d) ▸ e.monotone had'
    exact ⟨d, hdD, head⟩

/-- Every Scott-closed subset `A` of `Topology.WithScott (Set G)` is a directed-complete poset
(`Order.IsDirectedComplete`). -/
theorem isDirectedComplete_closedScottSubdcpo {G : Type u}
    {A : Set (Topology.WithScott (Set G))} (hA : IsClosed A) :
    Order.IsDirectedComplete (ClosedScottSubdcpo A) := by
  have hdc := Order.IsDirectedComplete.subtype_of_isClosed (isClosed_preimage_ofScott_image hA)
  let e := closedScottSubdcpoOrderIso A
  refine ⟨fun {E} hEne hEdir ↦ ?_⟩
  have hEdir' : DirectedOn (· ≤ ·) (e '' E) := by
    rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩
    obtain ⟨x, hx, h1, h2⟩ := hEdir x₁ hx₁ x₂ hx₂
    exact ⟨e x, ⟨x, hx, rfl⟩, e.monotone h1, e.monotone h2⟩
  obtain ⟨u, hulub⟩ := hdc.exists_isLUB (hEne.image e) hEdir'
  refine ⟨e.symm u, ⟨fun x hxE ↦ e.map_rel_iff.mp ((e.apply_symm_apply u).symm ▸
      hulub.1 ⟨x, hxE, rfl⟩), fun b hb ↦ e.map_rel_iff.mp ((e.apply_symm_apply u).symm ▸
      hulub.2 ?_)⟩⟩
  rintro _ ⟨x, hxE, rfl⟩; exact e.monotone (hb hxE)

/-- Every Scott-closed subset `A` of `Topology.WithScott (Set G)` is a continuous dcpo
(`Order.IsContinuousPreorder`). -/
theorem isContinuousPreorder_closedScottSubdcpo {G : Type u}
    {A : Set (Topology.WithScott (Set G))} (hA : IsClosed A) :
    Order.IsContinuousPreorder (ClosedScottSubdcpo A) := by
  have hcont := Order.IsContinuousPreorder.subtype_of_isClosed (isClosed_preimage_ofScott_image hA)
  let e := closedScottSubdcpoOrderIso A
  refine ⟨fun y ↦ ?_, fun y x₁ hx₁ x₂ hx₂ ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨z, hzy⟩ := hcont.nonempty_wayBelow (e y)
    have hez : e (e.symm z) = z := e.apply_symm_apply z
    exact ⟨e.symm z, (orderIso_wayBelow_iff e).mp (hez.symm ▸ hzy)⟩
  · obtain ⟨z, hzy, hz₁, hz₂⟩ := hcont.directedOn_wayBelow (e y)
      (e x₁) ((orderIso_wayBelow_iff e).mpr hx₁) (e x₂) ((orderIso_wayBelow_iff e).mpr hx₂)
    have hez : e (e.symm z) = z := e.apply_symm_apply z
    exact ⟨e.symm z, (orderIso_wayBelow_iff e).mp (hez.symm ▸ hzy),
      e.map_rel_iff.mp (hez.symm ▸ hz₁), e.map_rel_iff.mp (hez.symm ▸ hz₂)⟩
  · refine ⟨fun _ hx ↦ WayBelow.le_of_preorder hx, fun b hb ↦ ?_⟩
    refine e.map_rel_iff.mp ((hcont.isLUB_wayBelow (e y)).2 fun z hzy ↦ ?_)
    have hez : e (e.symm z) = z := e.apply_symm_apply z
    exact hez ▸ e.monotone (hb ((orderIso_wayBelow_iff e).mp (hez.symm ▸ hzy)))

/-- The subspace topology on `ClosedScottSubdcpo A` for a Scott-closed subset `A` coincides with
its intrinsic Scott topology. -/
theorem subtypeTopology_closedScottSubdcpo_eq_scott {G : Type u}
    {A : Set (Topology.WithScott (Set G))} (hA : IsClosed A) :
    (inferInstance : TopologicalSpace (ClosedScottSubdcpo A)) =
      Topology.scott (ClosedScottSubdcpo A) Set.univ := by
  have heq := Topology.WithScott.subtypeTopology_eq_scott_of_isClosed
    (isClosed_preimage_ofScott_image hA)
  have hpred : (fun x : Topology.WithScott (Set G) ↦
      Topology.WithScott.ofScott x ∈ Topology.WithScott.ofScott '' A) = (fun x ↦ x ∈ A) :=
    funext fun x ↦ propext ⟨fun ⟨y, hyA, hyx⟩ ↦ by have : y = x := hyx; rwa [← this],
      fun hxA ↦ ⟨x, hxA, rfl⟩⟩
  dsimp only [ClosedScottSubdcpo]
  rw [← hpred]
  exact heq

private noncomputable def powersetScottFrameHom (G : Type u) :
    FrameHom (Order.FreeFrame G) (TopologicalSpace.Opens (Topology.WithScott (Set G))) where
  toFun := Order.powersetScottOpensOrderIso G
  map_inf' a b := OrderIso.map_inf (Order.powersetScottOpensOrderIso G) a b
  map_top' := OrderIso.map_top (Order.powersetScottOpensOrderIso G)
  map_sSup' S :=
    (@OrderIso.map_sSup _ _ _ _ (Order.powersetScottOpensOrderIso G) S).trans sSup_image.symm

/-- Restriction frame homomorphism $q : \mathcal{O}(\Sigma^G) \to \mathcal{O}(A)$ induced by the
subspace inclusion `ClosedScottSubdcpo A → Topology.WithScott (Set G)`. -/
noncomputable def domainQuot {G : Type u} (A : Set (Topology.WithScott (Set G))) :
    FrameHom (Order.FreeFrame G) (TopologicalSpace.Opens (ClosedScottSubdcpo A)) :=
  (TopologicalSpace.Opens.comap ⟨Subtype.val, continuous_subtype_val⟩).comp
    (powersetScottFrameHom G)

/-- Pointwise evaluation characterization of `domainQuot A`. -/
@[simp, grind =] theorem mem_domainQuot_iff {G : Type u}
    (A : Set (Topology.WithScott (Set G))) (M : IdealisedMachine G) (y : ClosedScottSubdcpo A) :
    y ∈ domainQuot A M ↔ ∃ F ∈ M, (F : Set G) ⊆ Topology.WithScott.ofScott y.1 := by
  dsimp [domainQuot, powersetScottFrameHom]; exact Iff.rfl

/-- Canonical section $s : \mathcal{O}(A) \to \mathcal{O}(\Sigma^G)$ of `domainQuot A`, sending an
open `V` of `A` to `{F : Finset G | ∀ y ∈ A, F ⊆ y → y ∈ V}`. -/
def domainSection {G : Type u} (A : Set (Topology.WithScott (Set G)))
    (V : TopologicalSpace.Opens (ClosedScottSubdcpo A)) : IdealisedMachine G where
  carrier := {x : (Finset G)ᵒᵈ |
    ∀ y : ClosedScottSubdcpo A,
      ((OrderDual.ofDual x : Finset G) : Set G) ⊆ Topology.WithScott.ofScott y.1 → y ∈ V}
  lower' _ _ hle hx₁ y hy₂ :=
    hx₁ y ((Finset.coe_subset.mpr (OrderDual.ofDual_le_ofDual.mp hle)).trans hy₂)

/-- Membership characterization for `domainSection A V`. -/
@[simp, grind =] theorem mem_domainSection_iff {G : Type u}
    (A : Set (Topology.WithScott (Set G))) (V : TopologicalSpace.Opens (ClosedScottSubdcpo A))
    (F : Finset G) :
    F ∈ domainSection A V ↔
      ∀ y : ClosedScottSubdcpo A, (F : Set G) ⊆ Topology.WithScott.ofScott y.1 → y ∈ V := by
  dsimp [domainSection]; exact Iff.rfl

/-- `domainSection A` is a right inverse (section) of `domainQuot A`. -/
@[simp] theorem domainQuot_domainSection {G : Type u}
    (A : Set (Topology.WithScott (Set G))) (V : TopologicalSpace.Opens (ClosedScottSubdcpo A)) :
    domainQuot A (domainSection A V) = V := by
  ext y
  change y ∈ domainQuot A (domainSection A V) ↔ y ∈ V
  rw [mem_domainQuot_iff]
  refine ⟨fun ⟨F, hFV, hFy⟩ ↦ hFV y hFy, fun hyV ↦ ?_⟩
  obtain ⟨W, hWopen, hVW⟩ := isOpen_induced_iff.mp V.isOpen
  let Wopen : TopologicalSpace.Opens (Topology.WithScott (Set G)) := ⟨W, hWopen⟩
  have hyW' : y.1 ∈ Order.powersetScottOpensOrderIso G
      ((Order.powersetScottOpensOrderIso G).symm Wopen) := by
    rw [OrderIso.apply_symm_apply]; exact (Set.ext_iff.mp hVW y).mpr hyV
  rw [Order.powersetScottOpensOrderIso_apply] at hyW'
  obtain ⟨F, hFW, hFy⟩ := hyW'
  refine ⟨F, fun z hFz ↦ ?_, hFy⟩
  have hzW : z.1 ∈ Order.powersetScottOpensOrderIso G
      ((Order.powersetScottOpensOrderIso G).symm Wopen) :=
    (Order.powersetScottOpensOrderIso_apply G _ z.1).mpr ⟨F, hFW, hFz⟩
  rw [OrderIso.apply_symm_apply] at hzW
  exact (Set.ext_iff.mp hVW z).mp hzW

/-- Canonical image of a localic point `ξ : Locale.PT (Order.FramePresentation G R)` in
`Topology.WithScott (Set G)`. -/
def ptToScottSet {G : Type u} (R : Set (Order.FreeFrame G × Order.FreeFrame G))
    (ξ : Locale.PT (Order.FramePresentation G R)) : Topology.WithScott (Set G) :=
  Topology.WithScott.toScott {g : G | ξ (Order.FramePresentation.of g)}

/-- Factored universal quantification predicate on
`V : TopologicalSpace.Opens (ClosedScottSubdcpo A)`: there is a finite formal cover `S` such
that every `y ∈ A` containing some `F ∈ S` belongs to `V`. -/
def factoredAlgUniversalHalts {G : Type u}
    (R : Set (Order.FreeFrame G × Order.FreeFrame G))
    (A : Set (Topology.WithScott (Set G)))
    (V : TopologicalSpace.Opens (ClosedScottSubdcpo A)) : Prop :=
  ∃ S : Finset (Finset G), IsFiniteCover R S ∧
    ∀ F ∈ S, ∀ y : ClosedScottSubdcpo A, (F : Set G) ⊆ Topology.WithScott.ofScott y.1 → y ∈ V

/-- **Factored algorithm correctness**: over a domain embedding `ClosedScottSubdcpo A`, the
factored algorithm halts on `V` iff Algorithm 1 halts on `domainSection A V`. -/
theorem factored_algorithm_correctness {G : Type u}
    {R : Set (Order.FreeFrame G × Order.FreeFrame G)}
    (hcomp : IsCompactElement (⊤ : Order.FramePresentation G R))
    (A : Set (Topology.WithScott (Set G)))
    (V : TopologicalSpace.Opens (ClosedScottSubdcpo A)) :
    factoredAlgUniversalHalts R A V ↔ coversPresentation R (domainSection A V) :=
  (algUniversalHalts_toScott_iff R (domainSection A V)).symm.trans
    (algorithm_correctness hcomp (domainSection A V))

/-- Spatial point evaluation characterization of `factoredAlgUniversalHalts` when all points of
`⟨G | R⟩` embed into `A`. -/
theorem factoredAlgUniversalHalts_iff_forall_pt {G : Type u}
    {R : Set (Order.FreeFrame G × Order.FreeFrame G)}
    (hcomp : IsCompactElement (⊤ : Order.FramePresentation G R))
    [Order.IsSpatial (Order.FramePresentation G R)]
    {A : Set (Topology.WithScott (Set G))}
    (hA_pt : ∀ ξ : Locale.PT (Order.FramePresentation G R), ptToScottSet R ξ ∈ A)
    (V : TopologicalSpace.Opens (ClosedScottSubdcpo A)) :
    factoredAlgUniversalHalts R A V ↔
      ∀ ξ : Locale.PT (Order.FramePresentation G R), ⟨ptToScottSet R ξ, hA_pt ξ⟩ ∈ V := by
  rw [factored_algorithm_correctness hcomp A V, coversPresentation_iff_forall_haltsAt]
  refine forall_congr' fun ξ ↦ ?_
  rw [IdealisedMachine.haltsAt_iff]
  have hmem : ⟨ptToScottSet R ξ, hA_pt ξ⟩ ∈ domainQuot A (domainSection A V) ↔
      ⟨ptToScottSet R ξ, hA_pt ξ⟩ ∈ V := by rw [domainQuot_domainSection A V]
  rw [← hmem, mem_domainQuot_iff]
  refine exists_congr fun F ↦ and_congr_right fun _ ↦ ?_
  simp only [ptToScottSet, Topology.WithScott.ofScott_toScott, Set.subset_def, Finset.mem_coe,
    Set.mem_ofPred_eq]


end Papers.arxiv_2209_11339
