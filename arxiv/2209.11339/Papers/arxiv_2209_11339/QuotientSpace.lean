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
public import PaperLib.Topology.CompactOpen.CoreCompact

/-!
# Quotient Topology on Opens and Exponentiability Criteria

Formalizes Section 3.2.1 (*The space of opens as a topological space*) of Faul and Manuell's
*Machine Space I: Weak exponentials and quantification over compact spaces* (`arXiv:2209.11339`,
lines 428–510) under standard Lean axioms:

1. **Scott quotient topology on $\mathcal{O} X$ (Proposition 3.7 & Remark 3.8)**:
   `isQuotientMap_scott_of_surjective_scottContinuous` and `isQuotientMap_spatialMachineQuot`,
   establishing that for any generating family `g : G → Opens X`, the machine-space quotient map
   `spatialMachineQuot g : MachineSpacePt G → Topology.WithScott (Opens X)` is a topological
   quotient map, so the quotient topology on $\mathcal{O} X$ coincides with the Scott topology.
2. **Coincidence with the exponential transpose on locally compact spaces (Lemma 3.9)**:
   `scottEval`, `continuous_scottEval`, `scottEval_universal`, and
   `spatialMachineQuot_eq_exponentialMap`, proving that when `X` is core-compact,
   `spatialMachineQuot g` equals the unique continuous exponential transpose $\Sigma^{i_X}$ of
   `spatialWeakEval g`.
3. **Continuous section criterion for exponentiability (Proposition 3.10)**:
   `evalFromSection`, `continuous_evalFromSection`, `evalFromSection_iff_mem`,
   `evalFromSection_universal`, and `coreCompactSpace_of_section_spatialMachineQuot`, showing
   that a continuous section `s : Topology.WithScott (Opens X) → MachineSpacePt G` of
   `spatialMachineQuot g` induces a continuous evaluation map on $\mathcal{O} X \times X$
   satisfying the universal property of $\Sigma^X$ in `Top`, forcing `CoreCompactSpace X`.
4. **Pullback-stable quotient criterion for exponentiability (Proposition 3.11)**:
   `continuous_scottEval_of_isQuotientMap_prodMap`,
   `scottEval_exponential_of_isQuotientMap_prodMap`, and
   `coreCompactSpace_of_isQuotientMap_prodMap_spatialMachineQuot`, proving via Day's
   pullback-stable quotient argument that if `Prod.map (spatialMachineQuot g) id` is a quotient
   map, then $\mathcal{O} X$ with the Scott topology is the exponential $\Sigma^X$ and `X` is
   core-compact.

## Main declarations

- `Papers.arxiv_2209_11339.isQuotientMap_scott_of_surjective_scottContinuous`: surjective
  Scott-continuous join-semilattice homomorphisms out of directed-complete join-semilattices are
  topological quotient maps for the Scott topologies.
- `Papers.arxiv_2209_11339.isQuotientMap_spatialMachineQuot`: `spatialMachineQuot g` is a
  topological quotient map whenever `Order.FreeFrame.lift g` is surjective.
- `Papers.arxiv_2209_11339.scottEval`, `Papers.arxiv_2209_11339.continuous_scottEval`,
  `Papers.arxiv_2209_11339.scottEval_universal`,
  `Papers.arxiv_2209_11339.spatialMachineQuot_eq_exponentialMap`: canonical evaluation map on
  `Topology.WithScott (Opens X) × X` and identification of `spatialMachineQuot g` with the
  exponential transpose $\Sigma^{i_X}$ when `CoreCompactSpace X`.
- `Papers.arxiv_2209_11339.evalFromSection`,
  `Papers.arxiv_2209_11339.continuous_evalFromSection`,
  `Papers.arxiv_2209_11339.evalFromSection_iff_mem`,
  `Papers.arxiv_2209_11339.evalFromSection_universal`,
  `Papers.arxiv_2209_11339.coreCompactSpace_of_section_spatialMachineQuot`: exponential structure
  and core-compactness induced by a continuous section of `spatialMachineQuot g`.
- `Papers.arxiv_2209_11339.continuous_scottEval_of_isQuotientMap_prodMap`,
  `Papers.arxiv_2209_11339.scottEval_exponential_of_isQuotientMap_prodMap`,
  `Papers.arxiv_2209_11339.coreCompactSpace_of_isQuotientMap_prodMap_spatialMachineQuot`:
  exponential structure and core-compactness when `Prod.map (spatialMachineQuot g) id` is a
  quotient map.

## Source correspondence

- `main.tex` (`arXiv:2209.11339`, Section 3.2.1):
  - Proposition 3.7 & Remark 3.8 (lines 432–447):
    `isQuotientMap_scott_of_surjective_scottContinuous`,
    `isOpen_scott_iff_preimage_isOpen_of_surjective_scottContinuous`,
    `isQuotientMap_spatialMachineQuot`, `isOpen_scott_opens_iff_preimage_spatialMachineQuot`.
  - Lemma 3.9, `\label{lem:qbar_eq_q}` (lines 451–472): `scottEval`, `continuous_scottEval`,
    `scottEval_universal`, `existsUnique_exponentialTranspose_spatialWeakEval`,
    `spatialMachineQuot_eq_exponentialMap`.
  - Proposition 3.10, `\label{prop:section_to_machine_space_quotient_gives_exponential}`
    (lines 477–483): `evalFromSection`, `continuous_evalFromSection`, `evalFromSection_iff_mem`,
    `evalFromSection_universal`, `coreCompactSpace_of_section_spatialMachineQuot`.
  - Proposition 3.11, `\label{prop:quotient_prod_gives_exponential}` (lines 486–509):
    `continuous_scottEval_of_isQuotientMap_prodMap`,
    `scottEval_exponential_of_isQuotientMap_prodMap`,
    `coreCompactSpace_of_isQuotientMap_prodMap_spatialMachineQuot`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_11339

open Order Topology TopologicalSpace
open PaperLib PaperLib.Topology PaperLib.ContinuousMap

universe u v w

/-! ### 1. Scott Quotient Topology on Opens (Proposition 3.7 & Remark 3.8) -/

private lemma scottContinuous_of_frameHom {M : Type u} {N : Type v} [Order.Frame M] [Order.Frame N]
    (φ : FrameHom M N) : ScottContinuous φ := by
  intro D _ _ a hDlub
  refine ⟨?_, fun b hb ↦ ?_⟩
  · rintro _ ⟨d, hdD, rfl⟩
    exact OrderHomClass.mono φ (hDlub.1 hdD)
  · rw [← hDlub.sSup_eq, map_sSup]
    refine sSup_le ?_
    rintro _ ⟨d, hdD, rfl⟩
    exact hb ⟨d, hdD, rfl⟩

/-- **Remark 3.8**: any surjective Scott-continuous join-semilattice homomorphism from a
directed-complete join-semilattice `P` onto a join-semilattice `Q` is a topological quotient map
between the corresponding Scott spaces. -/
theorem isQuotientMap_scott_of_surjective_scottContinuous {P : Type u} {Q : Type v}
    [SemilatticeSup P] [SemilatticeSup Q] [Order.IsDirectedComplete P]
    {f : P → Q} (hf_surj : Function.Surjective f)
    (hf_scott : ScottContinuous f) (hf_sup : ∀ a b, f (a ⊔ b) = f a ⊔ f b) :
    Topology.IsQuotientMap
      (fun p : Topology.WithScott P ↦
        Topology.WithScott.toScott (f (Topology.WithScott.ofScott p))) :=
  Topology.WithScott.isQuotientMap_of_surjective_scottContinuous hf_surj hf_scott hf_sup

/-- Open-set characterization for `isQuotientMap_scott_of_surjective_scottContinuous`: the quotient
topology induced on `Q` coincides with the Scott topology. -/
theorem isOpen_scott_iff_preimage_isOpen_of_surjective_scottContinuous {P : Type u} {Q : Type v}
    [SemilatticeSup P] [SemilatticeSup Q] [Order.IsDirectedComplete P]
    {f : P → Q} (hf_surj : Function.Surjective f)
    (hf_scott : ScottContinuous f) (hf_sup : ∀ a b, f (a ⊔ b) = f a ⊔ f b)
    (U : Set (Topology.WithScott Q)) :
    IsOpen U ↔
      IsOpen ((fun p : Topology.WithScott P ↦
        Topology.WithScott.toScott (f (Topology.WithScott.ofScott p))) ⁻¹' U) :=
  (isQuotientMap_scott_of_surjective_scottContinuous hf_surj hf_scott hf_sup).isOpen_preimage.symm

/-- **Proposition 3.7**: whenever `g : G → Opens X` generates `Opens X` (i.e.
`Order.FreeFrame.lift g` is surjective), the map
`spatialMachineQuot g : MachineSpacePt G → Topology.WithScott (Opens X)` is a topological quotient
map, so the quotient topology induced on $\mathcal{O} X$ by $\overline{q}$ is the Scott topology. -/
theorem isQuotientMap_spatialMachineQuot {X : Type u} [TopologicalSpace X] {G : Type v}
    {g : G → Opens X} (hg : Function.Surjective (Order.FreeFrame.lift g)) :
    Topology.IsQuotientMap (spatialMachineQuot g) := by
  have heq :
      (fun p : Topology.WithScott (Order.FreeFrame G) ↦
        Topology.WithScott.toScott (Order.FreeFrame.lift g (Topology.WithScott.ofScott p))) =
      spatialMachineQuot g := by
    funext m
    exact congrArg Topology.WithScott.toScott (spatialMachineQuot_apply g m).symm
  rw [← heq]
  exact isQuotientMap_scott_of_surjective_scottContinuous (P := Order.FreeFrame G) (Q := Opens X)
    hg (scottContinuous_of_frameHom (Order.FreeFrame.lift g))
    (fun a b ↦ map_sup (Order.FreeFrame.lift g) a b)

/-- A subset `U : Set (Topology.WithScott (Opens X))` is Scott-open if and only if its preimage
under `spatialMachineQuot g` is Scott-open in `MachineSpacePt G`. -/
theorem isOpen_scott_opens_iff_preimage_spatialMachineQuot {X : Type u} [TopologicalSpace X]
    {G : Type v} {g : G → Opens X} (hg : Function.Surjective (Order.FreeFrame.lift g))
    (U : Set (Topology.WithScott (Opens X))) :
    IsOpen U ↔ IsOpen (spatialMachineQuot g ⁻¹' U) :=
  (isQuotientMap_spatialMachineQuot hg).isOpen_preimage.symm

/-! ### 2. Coincidence with the Exponential Transpose (Lemma 3.9) -/

/-- Canonical evaluation map $\mathrm{ev} : \mathcal{O} X \times X \to \Sigma$ sending `(U, x)` to
`x ∈ Topology.WithScott.ofScott U`. -/
def scottEval {X : Type u} [TopologicalSpace X]
    (p : Topology.WithScott (Opens X) × X) : Prop :=
  p.2 ∈ Topology.WithScott.ofScott p.1

/-- Unfolding equation for `scottEval`. -/
theorem scottEval_def {X : Type u} [TopologicalSpace X]
    (p : Topology.WithScott (Opens X) × X) :
    scottEval p = (p.2 ∈ Topology.WithScott.ofScott p.1) := by
  dsimp [scottEval]

/-- Pointwise evaluation characterization of `scottEval`. -/
@[simp, grind =] theorem scottEval_apply {X : Type u} [TopologicalSpace X]
    (U : Topology.WithScott (Opens X)) (x : X) :
    scottEval (U, x) ↔ x ∈ Topology.WithScott.ofScott U := by
  rw [scottEval_def]

/-- When `X` is core-compact, `scottEval : Topology.WithScott (Opens X) × X → Prop` is continuous.
-/
theorem continuous_scottEval {X : Type u} [TopologicalSpace X] [CoreCompactSpace X] :
    Continuous (scottEval (X := X)) := by
  rw [continuous_Prop, isOpen_prod_iff]
  rintro U x hxU
  obtain ⟨V, hxV, hVU⟩ :=
    CoreCompactSpace.exists_wayBelow_mem (U := Topology.WithScott.ofScott U) hxU
  refine ⟨Order.wayBelowIoi (Topology.WithScott.toScott V), (V : Set X),
    Topology.IsScott.isOpen_wayBelowIoi (Topology.WithScott.toScott V), V.isOpen, hVU, hxV, ?_⟩
  rintro ⟨W, y⟩ ⟨hVW, hyV⟩
  have hVW' : Order.WayBelow V (Topology.WithScott.ofScott W) := hVW
  exact hVW'.le hyV

private def openFiberOfContinuous {X : Type u} {A : Type w} [TopologicalSpace X]
    [TopologicalSpace A] {h : A × X → Prop} (hh : Continuous h) (a : A) :
    Topology.WithScott (Opens X) :=
  Topology.WithScott.toScott
    ⟨{x : X | h (a, x)}, by
      have hpre : IsOpen ((fun x : X ↦ h (a, x)) ⁻¹' {True}) :=
        isOpen_singleton_true.preimage (hh.comp (continuous_const.prodMk continuous_id))
      have heq : ((fun x : X ↦ h (a, x)) ⁻¹' {True}) = {x : X | h (a, x)} := by
        ext x
        simp
      rwa [heq] at hpre⟩

private lemma mem_openFiberOfContinuous_iff {X : Type u} {A : Type w} [TopologicalSpace X]
    [TopologicalSpace A] {h : A × X → Prop} (hh : Continuous h) (a : A) (x : X) :
    x ∈ Topology.WithScott.ofScott (openFiberOfContinuous hh a) ↔ h (a, x) := by
  dsimp [openFiberOfContinuous]
  rfl

private lemma continuous_openFiberOfContinuous {X : Type u} {A : Type w} [TopologicalSpace X]
    [TopologicalSpace A] {h : A × X → Prop} (hh : Continuous h) :
    Continuous (openFiberOfContinuous hh) := by
  rw [continuous_def]
  intro W hW
  rw [isOpen_iff_forall_mem_open]
  intro a₀ ha₀
  obtain ⟨hW_up, hW_inacc⟩ :=
    (Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := Set.univ)).mp hW
  have hopen_h : IsOpen (h ⁻¹' {True}) := isOpen_singleton_true.preimage hh
  let S : Opens A → Opens X := fun U ↦
    sSup {B : Opens X | (U : Set A) ×ˢ (B : Set X) ⊆ h ⁻¹' {True}}
  have hS_sub : ∀ (U : Opens A) {a : A} {x : X},
      a ∈ U → x ∈ S U → h (a, x) := by
    intro U a x haU hxS
    obtain ⟨B, hB, hxB⟩ := Opens.mem_sSup.mp hxS
    exact of_eq_true (hB (Set.mk_mem_prod haU hxB))
  have hS_anti : Antitone S := fun U₁ U₂ h₁₂ ↦
    sSup_le_sSup fun B hB ↦ Set.Subset.trans (Set.prod_mono_left h₁₂) hB
  let D : Set (Topology.WithScott (Opens X)) :=
    (fun U : Opens A ↦ Topology.WithScott.toScott (S U)) '' {U : Opens A | a₀ ∈ U}
  have hDne : D.Nonempty := ⟨Topology.WithScott.toScott (S ⊤), ⊤, trivial, rfl⟩
  have hDdir : DirectedOn (· ≤ ·) D := by
    rintro _ ⟨U₁, ha₁, rfl⟩ _ ⟨U₂, ha₂, rfl⟩
    exact ⟨Topology.WithScott.toScott (S (U₁ ⊓ U₂)), ⟨U₁ ⊓ U₂, ⟨ha₁, ha₂⟩, rfl⟩,
      hS_anti inf_le_left, hS_anti inf_le_right⟩
  have hDlub : IsLUB D (openFiberOfContinuous hh a₀) := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨U, ha₀U, rfl⟩ x hxS
      exact (mem_openFiberOfContinuous_iff hh a₀ x).mpr (hS_sub U ha₀U hxS)
    · intro B hB x hx
      have hax : (a₀, x) ∈ h ⁻¹' {True} :=
        Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr
          (eq_true ((mem_openFiberOfContinuous_iff hh a₀ x).mp hx)))
      obtain ⟨U₀, B₀, hU₀, hB₀, ha₀U, hxB, hsub⟩ := isOpen_prod_iff.mp hopen_h a₀ x hax
      have hxS : x ∈ S ⟨U₀, hU₀⟩ := Opens.mem_sSup.mpr ⟨⟨B₀, hB₀⟩, hsub, hxB⟩
      have hle : Topology.WithScott.toScott (S ⟨U₀, hU₀⟩) ≤ B :=
        hB ⟨⟨U₀, hU₀⟩, ha₀U, rfl⟩
      exact hle hxS
  obtain ⟨_, ⟨U, ha₀U, rfl⟩, hSU_W⟩ := dirSupInaccOn_univ.mp hW_inacc hDne hDdir hDlub ha₀
  refine ⟨(U : Set A), ?_, U.isOpen, ha₀U⟩
  intro a haU
  have hle : Topology.WithScott.toScott (S U) ≤ openFiberOfContinuous hh a := fun x hxS ↦
    (mem_openFiberOfContinuous_iff hh a x).mpr (hS_sub U haU hxS)
  exact hW_up hle hSU_W

/-- Universal property of `(Topology.WithScott (Opens X), scottEval)` as the exponential $\Sigma^X$
in `Top` when `X` is core-compact. -/
theorem scottEval_universal {X : Type u} [TopologicalSpace X] [CoreCompactSpace X]
    {A : Type w} [TopologicalSpace A] {h : A × X → Prop} (hh : Continuous h) :
    ∃! q : A → Topology.WithScott (Opens X),
      Continuous q ∧ ∀ a x, scottEval (q a, x) ↔ h (a, x) := by
  have _ := (continuous_scottEval (X := X))
  refine ⟨openFiberOfContinuous hh,
    ⟨continuous_openFiberOfContinuous hh, fun a x ↦ mem_openFiberOfContinuous_iff hh a x⟩, ?_⟩
  rintro q ⟨_, hq_eval⟩
  funext a
  have hopens : Topology.WithScott.ofScott (q a) =
      Topology.WithScott.ofScott (openFiberOfContinuous hh a) := by
    ext x
    exact (hq_eval a x).trans (mem_openFiberOfContinuous_iff hh a x).symm
  exact hopens

/-- When `X` is core-compact, there exists a unique continuous exponential transpose
`q : MachineSpacePt G → Topology.WithScott (Opens X)` of `spatialWeakEval g`. -/
theorem existsUnique_exponentialTranspose_spatialWeakEval {X : Type u} [TopologicalSpace X]
    [CoreCompactSpace X] {G : Type v} (g : G → Opens X) :
    ∃! q : MachineSpacePt G → Topology.WithScott (Opens X),
      Continuous q ∧ ∀ m x, (x ∈ Topology.WithScott.ofScott (q m)) ↔ spatialWeakEval g (m, x) :=
  scottEval_universal (continuous_spatialWeakEval g)

/-- **Lemma 3.9** (`lem:qbar_eq_q`): when `X` is locally compact / core-compact,
`spatialMachineQuot g` equals the unique continuous map
`q : MachineSpacePt G → Topology.WithScott (Opens X)` characterized by
`∀ m x, (x ∈ Topology.WithScott.ofScott (q m)) ↔ spatialWeakEval g (m, x)` (the exponential
transpose $\Sigma^{i_X}$ of $\widetilde{\mathrm{ev}}$). -/
theorem spatialMachineQuot_eq_exponentialMap {X : Type u} [TopologicalSpace X]
    [CoreCompactSpace X] {G : Type v} (g : G → Opens X)
    {q : MachineSpacePt G → Topology.WithScott (Opens X)}
    (hq_cont : Continuous q)
    (hq_eval : ∀ m x, (x ∈ Topology.WithScott.ofScott (q m)) ↔ spatialWeakEval g (m, x)) :
    spatialMachineQuot g = q := by
  obtain ⟨_, _, huniq⟩ := existsUnique_exponentialTranspose_spatialWeakEval g
  have h1 : Continuous (spatialMachineQuot g) ∧
      ∀ m x, (x ∈ Topology.WithScott.ofScott (spatialMachineQuot g m)) ↔
        spatialWeakEval g (m, x) :=
    ⟨continuous_spatialMachineQuot g,
      fun m x ↦ (spatialWeakEval_iff_mem_spatialMachineQuot g m x).symm⟩
  exact (huniq (spatialMachineQuot g) h1).trans (huniq q ⟨hq_cont, hq_eval⟩).symm

/-! ### 3. Continuous Section Criterion for Exponentiability (Proposition 3.10) -/

private lemma mem_finset_inf_opens {X : Type u} {G : Type v} [TopologicalSpace X]
    (F : Finset G) (g : G → Opens X) (x : X) :
    x ∈ F.inf g ↔ ∀ b ∈ F, x ∈ g b := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a s _ ih => simp [Finset.inf_insert, ih]

private def branchLiftPred {X : Type u} {G : Type v} {A : Type w} [TopologicalSpace X]
    [TopologicalSpace A] (g : G → Opens X) (h : A × X → Prop) (a : A) (F : Finset G) : Prop :=
  ∃ U : Opens A, a ∈ U ∧ (U : Set A) ×ˢ (⋂ b ∈ F, (g b : Set X)) ⊆ h ⁻¹' {True}

private def weakExponentialTranspose {X : Type u} {G : Type v} {A : Type w} [TopologicalSpace X]
    [TopologicalSpace A] (g : G → Opens X) (h : A × X → Prop) (a : A) : MachineSpacePt G :=
  Topology.WithScott.toScott
    (⨆ (F : Finset G) (_ : branchLiftPred g h a F), Order.FreeFrame.principal F)

private lemma mem_weakExponentialTranspose_iff {X : Type u} {G : Type v} {A : Type w}
    [TopologicalSpace X] [TopologicalSpace A] (g : G → Opens X) (h : A × X → Prop)
    (a : A) (F₀ : Finset G) :
    F₀ ∈ Topology.WithScott.ofScott (weakExponentialTranspose g h a) ↔
      branchLiftPred g h a F₀ := by
  change F₀ ∈ ⨆ (F : Finset G) (_ : branchLiftPred g h a F), Order.FreeFrame.principal F ↔ _
  simp only [Order.FreeFrame.mem_iSup, Order.FreeFrame.mem_principal_iff]
  refine ⟨?_, fun hF₀ ↦ ⟨F₀, hF₀, Finset.Subset.refl F₀⟩⟩
  rintro ⟨F, ⟨U, haU, hsub⟩, hFF₀⟩
  refine ⟨U, haU, fun p hp ↦ hsub ⟨hp.1, Set.mem_iInter₂.mpr fun b hbF ↦ ?_⟩⟩
  exact Set.mem_iInter₂.mp hp.2 b (hFF₀ hbF)

private lemma continuous_weakExponentialTranspose {X : Type u} {G : Type v} {A : Type w}
    [TopologicalSpace X] [TopologicalSpace A] (g : G → Opens X) (h : A × X → Prop) :
    Continuous (weakExponentialTranspose g h) := by
  rw [continuous_def]
  intro 𝒱 h𝒱
  rw [isOpen_iff_forall_mem_open]
  intro a₀ ha₀
  obtain ⟨h𝒱_up, h𝒱_inacc⟩ :=
    (Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := Set.univ)).mp h𝒱
  let 𝒟 : Set (MachineSpacePt G) :=
    {Topology.WithScott.toScott (Order.FreeFrame.finsetCompact S) |
      (S : Finset (Finset G)) (_ : ∀ F ∈ S, branchLiftPred g h a₀ F)}
  have h𝒟_ne : 𝒟.Nonempty :=
    ⟨Topology.WithScott.toScott (Order.FreeFrame.finsetCompact ∅), ∅, by simp, rfl⟩
  have h𝒟_dir : DirectedOn (· ≤ ·) 𝒟 := by
    classical
    rintro _ ⟨S₁, hS₁, rfl⟩ _ ⟨S₂, hS₂, rfl⟩
    refine ⟨Topology.WithScott.toScott (Order.FreeFrame.finsetCompact (S₁ ∪ S₂)),
      ⟨S₁ ∪ S₂, fun F hF ↦ (Finset.mem_union.mp hF).elim (hS₁ F) (hS₂ F), rfl⟩, ?_, ?_⟩
    · intro (F' : Finset G) hF'
      change F' ∈ Order.FreeFrame.finsetCompact S₁ at hF'
      change F' ∈ Order.FreeFrame.finsetCompact (S₁ ∪ S₂)
      rw [Order.FreeFrame.mem_finsetCompact_iff] at hF' ⊢
      obtain ⟨F, hFS₁, hsub⟩ := hF'
      exact ⟨F, Finset.mem_union_left S₂ hFS₁, hsub⟩
    · intro (F' : Finset G) hF'
      change F' ∈ Order.FreeFrame.finsetCompact S₂ at hF'
      change F' ∈ Order.FreeFrame.finsetCompact (S₁ ∪ S₂)
      rw [Order.FreeFrame.mem_finsetCompact_iff] at hF' ⊢
      obtain ⟨F, hFS₂, hsub⟩ := hF'
      exact ⟨F, Finset.mem_union_right S₁ hFS₂, hsub⟩
  have h𝒟_lub : IsLUB 𝒟 (weakExponentialTranspose g h a₀) := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨S, hS, rfl⟩ (F' : Finset G) hF'
      change F' ∈ Order.FreeFrame.finsetCompact S at hF'
      rw [Order.FreeFrame.mem_finsetCompact_iff] at hF'
      obtain ⟨F, hFS, hsub⟩ := hF'
      change F' ∈ Topology.WithScott.ofScott (weakExponentialTranspose g h a₀)
      rw [mem_weakExponentialTranspose_iff]
      obtain ⟨U, ha₀U, hsubU⟩ := hS F hFS
      refine ⟨U, ha₀U, fun p hp ↦ hsubU ⟨hp.1, Set.mem_iInter₂.mpr fun b hbF ↦ ?_⟩⟩
      exact Set.mem_iInter₂.mp hp.2 b (hsub hbF)
    · intro B hB (F' : Finset G) hF'
      change F' ∈ Topology.WithScott.ofScott (weakExponentialTranspose g h a₀) at hF'
      rw [mem_weakExponentialTranspose_iff] at hF'
      have hmem : Topology.WithScott.toScott (Order.FreeFrame.finsetCompact {F'}) ∈ 𝒟 :=
        ⟨{F'}, by simpa using hF', rfl⟩
      have hle : Order.FreeFrame.finsetCompact {F'} ≤ Topology.WithScott.ofScott B := hB hmem
      exact hle
        ((Order.FreeFrame.mem_finsetCompact_iff {F'} F').mpr ⟨F', by simp, Finset.Subset.refl _⟩)
  obtain ⟨_, ⟨S, hS, rfl⟩, hS𝒱⟩ := dirSupInaccOn_univ.mp h𝒱_inacc h𝒟_ne h𝒟_dir h𝒟_lub ha₀
  choose U_F ha₀U hsubU using fun F : S ↦ hS F.1 F.2
  refine ⟨⋂ F : S, (U_F F : Set A), ?_, ?_, ?_⟩
  · intro a haN
    refine h𝒱_up (fun (F' : Finset G) hF' ↦ ?_) hS𝒱
    change F' ∈ Order.FreeFrame.finsetCompact S at hF'
    rw [Order.FreeFrame.mem_finsetCompact_iff] at hF'
    obtain ⟨F, hFS, hsub⟩ := hF'
    change F' ∈ Topology.WithScott.ofScott (weakExponentialTranspose g h a)
    rw [mem_weakExponentialTranspose_iff]
    have haUF : a ∈ (U_F ⟨F, hFS⟩ : Set A) := (Set.mem_iInter.mp haN ⟨F, hFS⟩)
    refine ⟨U_F ⟨F, hFS⟩, haUF, fun p hp ↦ ?_⟩
    exact hsubU ⟨F, hFS⟩ ⟨hp.1, Set.mem_iInter₂.mpr fun b hbF ↦
      Set.mem_iInter₂.mp hp.2 b (hsub hbF)⟩
  · exact isOpen_iInter_of_finite fun F : S ↦ (U_F F).isOpen
  · exact Set.mem_iInter.mpr fun F : S ↦ ha₀U F

private lemma exists_continuous_weakExponentialTranspose {X : Type u} {G : Type v} {A : Type w}
    [TopologicalSpace X] [TopologicalSpace A] {g : G → Opens X}
    (hg : Function.Surjective (Order.FreeFrame.lift g)) {h : A × X → Prop} (hh : Continuous h) :
    ∃ k : A → MachineSpacePt G,
      Continuous k ∧ ∀ a x, spatialWeakEval g (k a, x) ↔ h (a, x) := by
  refine ⟨weakExponentialTranspose g h, continuous_weakExponentialTranspose g h, fun a x ↦ ?_⟩
  rw [spatialWeakEval_apply]
  simp only [mem_weakExponentialTranspose_iff]
  constructor
  · rintro ⟨F, ⟨U, haU, hsub⟩, hxF⟩
    exact of_eq_true (hsub (Set.mk_mem_prod haU (Set.mem_iInter₂.mpr fun b hbF ↦ hxF b hbF)))
  · intro hax
    have hopen : IsOpen (h ⁻¹' {True}) := isOpen_singleton_true.preimage hh
    have hax' : (a, x) ∈ h ⁻¹' {True} :=
      Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr (eq_true hax))
    obtain ⟨U₀, W₀, hU₀, hW₀, haU₀, hxW₀, hsub⟩ := isOpen_prod_iff.mp hopen a x hax'
    obtain ⟨m, hm⟩ := hg ⟨W₀, hW₀⟩
    have hxm : x ∈ Order.FreeFrame.lift g m := hm.symm ▸ hxW₀
    rw [Order.FreeFrame.lift_apply, Opens.mem_iSup] at hxm
    simp only [Opens.mem_iSup, exists_prop] at hxm
    obtain ⟨F, hFm, hxF⟩ := hxm
    refine ⟨F, ⟨⟨U₀, hU₀⟩, haU₀, fun p hp ↦ hsub ⟨hp.1, ?_⟩⟩, (mem_finset_inf_opens F g x).mp hxF⟩
    have hpF : p.2 ∈ F.inf g :=
      (mem_finset_inf_opens F g p.2).mpr fun b hbF ↦ Set.mem_iInter₂.mp hp.2 b hbF
    have hpW : p.2 ∈ Order.FreeFrame.lift g m := by
      rw [Order.FreeFrame.lift_apply, Opens.mem_iSup]
      simp only [Opens.mem_iSup, exists_prop]
      exact ⟨F, hFm, hpF⟩
    rw [hm] at hpW
    exact hpW

/-- Evaluation map
$\widetilde{\mathrm{ev}} \circ (s \times \mathrm{id}_X) : \mathcal{O} X \times X \to \Sigma$
induced by a section `s` of `spatialMachineQuot g`. -/
def evalFromSection {X : Type u} [TopologicalSpace X] {G : Type v}
    (g : G → Opens X) (s : Topology.WithScott (Opens X) → MachineSpacePt G)
    (p : Topology.WithScott (Opens X) × X) : Prop :=
  spatialWeakEval g (s p.1, p.2)

/-- Unfolding equation for `evalFromSection`. -/
theorem evalFromSection_def {X : Type u} [TopologicalSpace X] {G : Type v}
    (g : G → Opens X) (s : Topology.WithScott (Opens X) → MachineSpacePt G)
    (p : Topology.WithScott (Opens X) × X) :
    evalFromSection g s p = spatialWeakEval g (s p.1, p.2) := by
  dsimp [evalFromSection]

/-- Pointwise evaluation characterization of `evalFromSection`. -/
@[simp, grind =] theorem evalFromSection_apply {X : Type u} [TopologicalSpace X] {G : Type v}
    (g : G → Opens X) (s : Topology.WithScott (Opens X) → MachineSpacePt G)
    (U : Topology.WithScott (Opens X)) (x : X) :
    evalFromSection g s (U, x) ↔ spatialWeakEval g (s U, x) := by
  rw [evalFromSection_def]

/-- Continuity of `evalFromSection g s` whenever `s` is continuous. -/
theorem continuous_evalFromSection {X : Type u} [TopologicalSpace X] {G : Type v}
    (g : G → Opens X) {s : Topology.WithScott (Opens X) → MachineSpacePt G}
    (hs_cont : Continuous s) :
    Continuous (evalFromSection g s) :=
  (continuous_spatialWeakEval g).comp (hs_cont.prodMap continuous_id)

/-- Set-theoretic evaluation identity
`evalFromSection g s (U, x) ↔ x ∈ Topology.WithScott.ofScott U` whenever `s` is a section of
`spatialMachineQuot g`. -/
theorem evalFromSection_iff_mem {X : Type u} [TopologicalSpace X] {G : Type v}
    {g : G → Opens X} {s : Topology.WithScott (Opens X) → MachineSpacePt G}
    (hs_sec : ∀ U, spatialMachineQuot g (s U) = U)
    (U : Topology.WithScott (Opens X)) (x : X) :
    evalFromSection g s (U, x) ↔ x ∈ Topology.WithScott.ofScott U := by
  rw [evalFromSection_apply, spatialWeakEval_iff_mem_spatialMachineQuot, hs_sec U]

/-- Universal property of `(Topology.WithScott (Opens X), evalFromSection g s)` as the exponential
$\Sigma^X$ in `Top` when `g` generates `Opens X` and `s` is a section of `spatialMachineQuot g`,
proved via `isQuotientMap_spatialMachineQuot`. -/
theorem evalFromSection_universal {X : Type u} [TopologicalSpace X] {G : Type v}
    {g : G → Opens X} (hg : Function.Surjective (Order.FreeFrame.lift g))
    {s : Topology.WithScott (Opens X) → MachineSpacePt G}
    (hs_sec : ∀ U, spatialMachineQuot g (s U) = U)
    {A : Type w} [TopologicalSpace A] {h : A × X → Prop} (hh : Continuous h) :
    ∃! h' : A → Topology.WithScott (Opens X),
      Continuous h' ∧ ∀ a x, evalFromSection g s (h' a, x) ↔ h (a, x) := by
  have hquot : Topology.IsQuotientMap (spatialMachineQuot g) := isQuotientMap_spatialMachineQuot hg
  obtain ⟨k, hk_cont, hk_eval⟩ := exists_continuous_weakExponentialTranspose hg hh
  refine ⟨spatialMachineQuot g ∘ k, ⟨hquot.continuous.comp hk_cont, fun a x ↦ ?_⟩, ?_⟩
  · rw [evalFromSection_iff_mem hs_sec, Function.comp_apply,
      ← spatialWeakEval_iff_mem_spatialMachineQuot, hk_eval]
  · rintro h'' ⟨_, hh''_eval⟩
    funext a
    have hopens : Topology.WithScott.ofScott (h'' a) =
        Topology.WithScott.ofScott ((spatialMachineQuot g ∘ k) a) := by
      ext x
      change x ∈ Topology.WithScott.ofScott (h'' a) ↔
        x ∈ Topology.WithScott.ofScott ((spatialMachineQuot g ∘ k) a)
      rw [← evalFromSection_iff_mem hs_sec, hh''_eval a x, Function.comp_apply,
        ← spatialWeakEval_iff_mem_spatialMachineQuot, hk_eval]
    exact hopens

private def opensToSierpinskiEquiv (X : Type u) [TopologicalSpace X] :
    Topology.WithScott (Opens X) ≃ C(X, Prop) where
  toFun U :=
    ⟨fun x ↦ x ∈ Topology.WithScott.ofScott U,
      continuous_Prop.mpr (Topology.WithScott.ofScott U).isOpen⟩
  invFun f :=
    Topology.WithScott.toScott ⟨{x : X | f x}, continuous_Prop.mp f.2⟩
  left_inv _ := rfl
  right_inv f := by
    ext x
    rfl

@[instance_reducible]
private def scottInducedPropTopology (X : Type u) [TopologicalSpace X] :
    TopologicalSpace C(X, Prop) :=
  TopologicalSpace.coinduced (opensToSierpinskiEquiv X) inferInstance

private def opensToSierpinskiHomeo (X : Type u) [TopologicalSpace X] :
    @Homeomorph (Topology.WithScott (Opens X)) C(X, Prop) _ (scottInducedPropTopology X) :=
  let : TopologicalSpace C(X, Prop) := scottInducedPropTopology X
  { toFun := opensToSierpinskiEquiv X
    invFun := (opensToSierpinskiEquiv X).symm
    left_inv := (opensToSierpinskiEquiv X).left_inv
    right_inv := (opensToSierpinskiEquiv X).right_inv
    continuous_toFun := continuous_coinduced_rng
    continuous_invFun := by
      rw [continuous_coinduced_dom]
      have hcomp : ((opensToSierpinskiEquiv X).symm ∘ opensToSierpinskiEquiv X) = id :=
        funext (opensToSierpinskiEquiv X).left_inv
      change Continuous ((opensToSierpinskiEquiv X).symm ∘ opensToSierpinskiEquiv X)
      rw [hcomp]
      exact continuous_id }

private lemma isConjoiningTopology_scottInducedPropTopology {X : Type u} [TopologicalSpace X]
    (heval_cont : Continuous (scottEval (X := X))) :
    ContinuousMap.IsConjoiningTopology (scottInducedPropTopology X) := by
  rw [ContinuousMap.isConjoiningTopology_iff]
  let : TopologicalSpace C(X, Prop) := scottInducedPropTopology X
  let hprod_homeo : (Topology.WithScott (Opens X)) × X ≃ₜ C(X, Prop) × X :=
    (opensToSierpinskiHomeo X).prodCongr (Homeomorph.refl X)
  have hcomp_eq : ((fun p : C(X, Prop) × X ↦ p.1 p.2) ∘ hprod_homeo) = scottEval := by
    funext ⟨U, x⟩
    change (x ∈ Topology.WithScott.ofScott U) = scottEval (U, x)
    rw [scottEval_def]
  have hcomp_cont : Continuous ((fun p : C(X, Prop) × X ↦ p.1 p.2) ∘ hprod_homeo) := by
    rw [hcomp_eq]
    exact heval_cont
  exact (hprod_homeo.isQuotientMap.continuous_iff).mpr hcomp_cont

/-- **Proposition 3.10** (`prop:section_to_machine_space_quotient_gives_exponential`): if
`g : G → Opens X` generates `Opens X` and `s : Topology.WithScott (Opens X) → MachineSpacePt G` is
a continuous section of `spatialMachineQuot g`, then `X` is core-compact. -/
theorem coreCompactSpace_of_section_spatialMachineQuot {X : Type u} [TopologicalSpace X]
    {G : Type v} {g : G → Opens X} (hg : Function.Surjective (Order.FreeFrame.lift g))
    {s : Topology.WithScott (Opens X) → MachineSpacePt G}
    (hs_cont : Continuous s) (hs_sec : ∀ U, spatialMachineQuot g (s U) = U) :
    CoreCompactSpace X := by
  have heval_eq : (scottEval (X := X)) = evalFromSection g s := by
    funext ⟨U, x⟩
    exact propext (evalFromSection_iff_mem hs_sec U x).symm
  have hconj : ContinuousMap.IsConjoiningTopology (scottInducedPropTopology X) := by
    refine isConjoiningTopology_scottInducedPropTopology ?_
    rw [heval_eq]
    exact continuous_evalFromSection g hs_cont
  have hsplit : ContinuousMap.IsSplittingTopology (scottInducedPropTopology X) := by
    rw [ContinuousMap.isSplittingTopology_def]
    intro A tA k hk
    let : TopologicalSpace A := tA
    let : TopologicalSpace C(X, Prop) := scottInducedPropTopology X
    obtain ⟨h', ⟨hh'_cont, hh'_eval⟩, _⟩ := evalFromSection_universal hg hs_sec hk
    have hk_eq : k = opensToSierpinskiHomeo X ∘ h' := by
      funext a
      ext x
      have heval_x : ((opensToSierpinskiHomeo X ∘ h') a) x = evalFromSection g s (h' a, x) := by
        rw [evalFromSection_iff_mem hs_sec]
        rfl
      rw [heval_x]
      exact (hh'_eval a x).symm
    rw [hk_eq]
    exact (opensToSierpinskiHomeo X).continuous.comp hh'_cont
  exact coreCompactSpace_iff_exists_splitting_conjoining_prop.mpr
    ⟨scottInducedPropTopology X, hsplit, hconj⟩

/-! ### 4. Pullback-Stable Quotient Criterion for Exponentiability (Proposition 3.11) -/

/-- If `Prod.map (spatialMachineQuot g) (id : X → X)` is a topological quotient map, then
`scottEval : Topology.WithScott (Opens X) × X → Prop` is continuous. -/
theorem continuous_scottEval_of_isQuotientMap_prodMap {X : Type u} [TopologicalSpace X]
    {G : Type v} {g : G → Opens X}
    (hprod : Topology.IsQuotientMap (Prod.map (spatialMachineQuot g) (id : X → X))) :
    Continuous (scottEval (X := X)) := by
  rw [hprod.continuous_iff]
  have hcomp_eq :
      (scottEval ∘ Prod.map (spatialMachineQuot g) (id : X → X)) = spatialWeakEval g := by
    funext ⟨m, x⟩
    exact propext (spatialWeakEval_iff_mem_spatialMachineQuot g m x).symm
  rw [hcomp_eq]
  exact continuous_spatialWeakEval g

/-- Exponential structure on `(Topology.WithScott (Opens X), scottEval)` when `g` generates
`Opens X` and `Prod.map (spatialMachineQuot g) (id : X → X)` is a quotient map. -/
theorem scottEval_exponential_of_isQuotientMap_prodMap {X : Type u} [TopologicalSpace X]
    {G : Type v} {g : G → Opens X} (hg : Function.Surjective (Order.FreeFrame.lift g))
    (hprod : Topology.IsQuotientMap (Prod.map (spatialMachineQuot g) (id : X → X))) :
    Continuous (scottEval (X := X)) ∧
      ∀ (A : Type w) [TopologicalSpace A] {h : A × X → Prop},
        Continuous h →
        ∃! h'' : A → Topology.WithScott (Opens X),
          Continuous h'' ∧ ∀ a x, scottEval (h'' a, x) ↔ h (a, x) := by
  refine ⟨continuous_scottEval_of_isQuotientMap_prodMap hprod, ?_⟩
  intro A _ h hh
  obtain ⟨h', hh'_cont, hh'_eval⟩ := exists_continuous_weakExponentialTranspose hg hh
  refine ⟨spatialMachineQuot g ∘ h',
    ⟨(continuous_spatialMachineQuot g).comp hh'_cont, fun a x ↦ ?_⟩, ?_⟩
  · rw [scottEval_apply, Function.comp_apply, ← spatialWeakEval_iff_mem_spatialMachineQuot,
      hh'_eval]
  · rintro k ⟨_, hk_eval⟩
    funext a
    have hopens : Topology.WithScott.ofScott (k a) =
        Topology.WithScott.ofScott ((spatialMachineQuot g ∘ h') a) := by
      ext x
      change x ∈ Topology.WithScott.ofScott (k a) ↔
        x ∈ Topology.WithScott.ofScott ((spatialMachineQuot g ∘ h') a)
      rw [← scottEval_apply, hk_eval a x, Function.comp_apply,
        ← spatialWeakEval_iff_mem_spatialMachineQuot, hh'_eval]
    exact hopens

/-- **Proposition 3.11** (`prop:quotient_prod_gives_exponential`): if `g : G → Opens X` generates
`Opens X` and `Prod.map (spatialMachineQuot g) (id : X → X)` is a topological quotient map, then
`X` is core-compact. -/
theorem coreCompactSpace_of_isQuotientMap_prodMap_spatialMachineQuot {X : Type u}
    [TopologicalSpace X] {G : Type v} {g : G → Opens X}
    (hg : Function.Surjective (Order.FreeFrame.lift g))
    (hprod : Topology.IsQuotientMap (Prod.map (spatialMachineQuot g) (id : X → X))) :
    CoreCompactSpace X := by
  obtain ⟨heval_cont, heval_univ⟩ := scottEval_exponential_of_isQuotientMap_prodMap hg hprod
  have hconj : ContinuousMap.IsConjoiningTopology (scottInducedPropTopology X) :=
    isConjoiningTopology_scottInducedPropTopology heval_cont
  have hsplit : ContinuousMap.IsSplittingTopology (scottInducedPropTopology X) := by
    rw [ContinuousMap.isSplittingTopology_def]
    intro A tA k hk
    let : TopologicalSpace A := tA
    let : TopologicalSpace C(X, Prop) := scottInducedPropTopology X
    obtain ⟨h'', ⟨hh''_cont, hh''_eval⟩, _⟩ := heval_univ A hk
    have hk_eq : k = opensToSierpinskiHomeo X ∘ h'' := by
      funext a
      ext x
      have heval_x : ((opensToSierpinskiHomeo X ∘ h'') a) x = scottEval (h'' a, x) := by
        change (x ∈ Topology.WithScott.ofScott (h'' a)) = scottEval (h'' a, x)
        rw [scottEval_def]
      rw [heval_x]
      exact (hh''_eval a x).symm
    rw [hk_eq]
    exact (opensToSierpinskiHomeo X).continuous.comp hh''_cont
  exact coreCompactSpace_iff_exists_splitting_conjoining_prop.mpr
    ⟨scottInducedPropTopology X, hsplit, hconj⟩

end Papers.arxiv_2209_11339
