module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruben Van Belle, "A categorical proof of
   the Carath\'eodory extension theorem", arXiv:2210.01720, https://arxiv.org/abs/2210.01720.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2210_01720.Defs
public import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Order.GaloisConnection.Basic

/-!
# Categories of (Co)lax Transformations and Weakly Final Functors

Formalizes Appendix B (final and weakly final functors and their colimit characterizations) and
Section 2 (completeness of `[F, G]^S`, `[F, G]_l^S`, `[F, G]_c^S`, adjoints `R_l` and `L_c`,
the induced adjunction `laxBar ⊣ colaxUnder`, monad/comonad strictness equivalences, and
completeness of `[F, G]_s`) under standard Lean axioms.

## Main declarations
- `final_from_punit_iff`, `final_iff_colimit_pre_isIso`: characterizations of final functors.
- `WeaklyFinal`, `weaklyFinal_of_final`, `weaklyFinal_from_punit_iff`, `weaklyFinal_iff_iSup_eq`:
  weakly final functors and their characterization via joins (colimits) in complete lattices.
- `HasCompleteFibers`, `PreservesSupOn`, `PreservesInfOn`, `PreservesNonemptyInfOn`,
  `MorphismSet.empty`: fiberwise completeness of poset-valued strict 2-functors and join/meet
  preservation on a morphism set `S`.
- `HasColaxTop`, `PreservesInfOn.hasColaxTop`, `completeLatticeSigma`, `completeLatticeLax`,
  `completeLatticeSigmaOfInf`, `completeLatticeColax`, `LaxSigmaTrans.forget_sSup`,
  `ColaxSigmaTrans.forget_sInf`: completeness of transformation posets and join/meet preservation.
- `rightAdjointLax`, `gc_forget_rightAdjointLax`, `leftAdjointColax`, `gc_leftAdjointColax_forget`:
  adjoints `U_l ⊣ R_l` and `L_c ⊣ U_c`.
- `laxBar`, `colaxUnder`, `gc_laxBar_colaxUnder`, `laxMonad`, `colaxComonad`: induced adjunction
  and closure/interior (co)monad pair.
- `IsStrictLax`, `IsStrictColax`, `strictness_tfae`, `SatisfiesStrictness`, `strictifyLax`,
  `gc_strictifyLax_toLax`, `strictifyColax`, `gc_toColax_strictifyColax`: equivalent strictness
  conditions and strictification adjoints.
- `strictSup`, `isLUB_strictifyLax_iSup`, `completeLatticeStrict`, `isGLB_strictifyColax_iInf`:
  completeness of `[F, G]_s` under the strictness condition.

## Source correspondence
- Ruben Van Belle, *"A categorical proof of the Carathéodory extension theorem"*,
  `arXiv:2210.01720`, Section 2 (`\label{2}`: Propositions 2.1, 2.3; Corollaries 2.2, 2.4) and
  Appendix B (`\label{B}`: Definitions B.1, B.3; Propositions B.2, B.4).
-/

public section

namespace Papers.arxiv_2210_01720

open CategoryTheory Bicategory

attribute [local instance] StrictPosetFunctor.instPartialOrder
universe w v u v₁ u₁ v₂ u₂ u₃

section WeaklyFinalFunctors

/-- A functor `F : Discrete PUnit ⥤ D` is final iff its image object is terminal in `D`. -/
theorem final_from_punit_iff {D : Type u₂} [Category.{v₂} D] (F : Discrete PUnit.{w + 1} ⥤ D) :
    F.Final ↔ Nonempty (Limits.IsTerminal (F.obj ⟨PUnit.unit⟩)) := by
  constructor
  · intro hF
    let toHom {d : D} (x : StructuredArrow d F) : d ⟶ F.obj ⟨PUnit.unit⟩ :=
      x.hom ≫ eqToHom (congrArg F.obj (Subsingleton.elim x.right ⟨PUnit.unit⟩))
    have hhom : ∀ {d : D} {a b : StructuredArrow d F}, (a ⟶ b) → a = b := by
      rintro d ⟨⟨⟨⟩⟩, ⟨⟨⟩⟩, ah⟩ ⟨⟨⟨⟩⟩, ⟨⟨⟩⟩, bh⟩ g
      have hw := g.w
      rw [Subsingleton.elim g.right (𝟙 _), CategoryTheory.Functor.map_id, Category.comp_id] at hw
      subst hw; rfl
    refine ⟨Limits.IsTerminal.ofUniqueHom (fun d ↦ ?_) (fun d f ↦ ?_)⟩
    · have := hF.out d; exact toHom (Classical.arbitrary (StructuredArrow d F))
    · have := hF.out d
      let x₀ := Classical.arbitrary (StructuredArrow d F)
      let x₁ : StructuredArrow d F := StructuredArrow.mk (Y := ⟨PUnit.unit⟩) f
      have hzz : ∀ y : StructuredArrow d F, Zigzag x₁ y → x₁ = y := fun y hy ↦ by
        induction hy with
        | refl => rfl
        | tail _ hstep ih => rcases hstep with ⟨⟨g⟩⟩ | ⟨⟨g⟩⟩
                             · exact ih.trans (hhom g)
                             · exact ih.trans (hhom g).symm
      have hf : toHom x₁ = f := by simp [toHom, x₁]
      rw [← hf, hzz x₀ (isPreconnected_zigzag x₁ x₀)]
  · rintro ⟨hT⟩
    refine ⟨fun d ↦ ?_⟩
    let u : StructuredArrow d F := StructuredArrow.mk (Y := ⟨PUnit.unit⟩) (hT.from d)
    have huniq : ∀ x : StructuredArrow d F, x = u := fun ⟨⟨⟨⟩⟩, ⟨⟨⟩⟩, h⟩ ↦ by
      have hh := hT.hom_ext h (hT.from d); subst hh; rfl
    exact @zigzag_isConnected _ _ ⟨u⟩ fun x y ↦ by rw [huniq x, huniq y]

/-- `F : C ⥤ D` between small categories is final iff `colimit.pre K F` is an isomorphism for
every cocomplete category `E` and functor `K : D ⥤ E`. -/
theorem final_iff_colimit_pre_isIso {C : Type v} [Category.{v} C]
    {D : Type v} [Category.{v} D] (F : C ⥤ D) :
    F.Final ↔ ∀ (E : Type (v + 1)) [Category.{v} E] [Limits.HasColimitsOfSize.{v, v} E]
      (K : D ⥤ E), IsIso (Limits.colimit.pre K F) :=
  ⟨fun _ _ _ _ _ ↦ inferInstance,
   fun h ↦ (Functor.final_iff_isIso_colimit_pre F).mpr fun K ↦ h (Type v) K⟩

/-- `F : C ⥤ D` is weakly final if `StructuredArrow d F` is nonempty for every `d : D`. -/
def WeaklyFinal {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (F : C ⥤ D) : Prop := ∀ d : D, Nonempty (StructuredArrow d F)

lemma weaklyFinal_iff {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (F : C ⥤ D) : WeaklyFinal F ↔ ∀ d : D, ∃ c : C, Nonempty (d ⟶ F.obj c) :=
  ⟨fun h d ↦ let ⟨s⟩ := h d; ⟨s.right, ⟨s.hom⟩⟩,
   fun h d ↦ let ⟨_, ⟨f⟩⟩ := h d; ⟨StructuredArrow.mk f⟩⟩

/-- Every final functor is weakly final. -/
lemma weaklyFinal_of_final {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (F : C ⥤ D) [F.Final] : WeaklyFinal F := fun _ ↦ inferInstance

/-- `F : Discrete PUnit ⥤ D` is weakly final iff its image object is weakly terminal in `D`. -/
lemma weaklyFinal_from_punit_iff {D : Type u₂} [Category.{v₂} D] (F : Discrete PUnit.{w + 1} ⥤ D) :
    WeaklyFinal F ↔ ∀ d : D, Nonempty (d ⟶ F.obj ⟨PUnit.unit⟩) := by
  rw [weaklyFinal_iff]
  exact ⟨fun h d ↦ let ⟨⟨⟨⟩⟩, hf⟩ := h d; hf, fun h d ↦ ⟨⟨PUnit.unit⟩, h d⟩⟩

/-- Composition of weakly final functors is weakly final. -/
lemma WeaklyFinal.comp {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {E : Type u₃} [Category.{v} E] {F : C ⥤ D} {G : D ⥤ E}
    (hF : WeaklyFinal F) (hG : WeaklyFinal G) : WeaklyFinal (F ⋙ G) := by
  rw [weaklyFinal_iff] at hF hG ⊢
  intro e; obtain ⟨d, ⟨f⟩⟩ := hG e; obtain ⟨c, ⟨g⟩⟩ := hF d; exact ⟨c, ⟨f ≫ G.map g⟩⟩

/-- The cocone over `K : D ⥤ P` into a complete lattice `P` whose apex is `⨆ d, K.obj d`. -/
noncomputable def iSupCocone {D : Type u₂} [Category.{v₂} D]
    {P : Type u₃} [CompleteLattice P] (K : D ⥤ P) : Limits.Cocone K :=
  ⟨⨆ d : D, K.obj d, ⟨fun d ↦ homOfLE (le_iSup (fun x ↦ K.obj x) d), fun _ _ _ ↦
    Subsingleton.elim _ _⟩⟩

/-- In a complete lattice viewed as a poset category, `⨆ d, K.obj d` is the colimit of `K`. -/
noncomputable def isColimitISupCocone {D : Type u₂} [Category.{v₂} D]
    {P : Type u₃} [CompleteLattice P] (K : D ⥤ P) : Limits.IsColimit (iSupCocone K) where
  desc s := homOfLE (iSup_le fun d ↦ leOfHom (s.ι.app d))
  fac _ _ := Subsingleton.elim _ _
  uniq _ _ _ := Subsingleton.elim _ _

/-- `F : C ⥤ D` is weakly final iff `⨆ c, K.obj (F.obj c) = ⨆ d, K.obj d` for every complete
lattice `P` and functor `K : D ⥤ P`. -/
theorem weaklyFinal_iff_iSup_eq {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D) :
    WeaklyFinal F ↔
      ∀ (P : Type u₃) [CompleteLattice P] (K : D ⥤ P),
        (⨆ c : C, K.obj (F.obj c)) = ⨆ d : D, K.obj d := by
  constructor
  · intro hF P _ K
    refine le_antisymm (iSup_le fun c ↦ le_iSup (fun d ↦ K.obj d) (F.obj c)) (iSup_le fun d ↦ ?_)
    obtain ⟨s⟩ := hF d
    exact (leOfHom (K.map s.hom)).trans (le_iSup (fun c ↦ K.obj (F.obj c)) s.right)
  · intro h d
    let K : D ⥤ Set (PUnit.{u₃ + 1}) :=
      { obj := fun x ↦ { _p : PUnit.{u₃ + 1} | ¬ Nonempty (StructuredArrow x F) }
        map := fun f ↦ homOfLE fun _ hx ⟨s⟩ ↦ hx ⟨StructuredArrow.mk (f ≫ s.hom)⟩
        map_id := fun _ ↦ Subsingleton.elim _ _
        map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
    have hKF : ∀ c : C, K.obj (F.obj c) = ∅ := fun c ↦ by
      ext ⟨⟩
      simp only [K, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
      exact ⟨StructuredArrow.mk (𝟙 (F.obj c))⟩
    have hsup : (⨆ x : D, K.obj x) = ∅ := by rw [← h (Set (PUnit.{u₃ + 1})) K]; simp [hKF]
    have hd : K.obj d ⊆ ∅ := by rw [← hsup]; exact le_iSup (fun x ↦ K.obj x) d
    by_contra hne; exact hd (a := PUnit.unit) hne

end WeaklyFinalFunctors

section FiberCompleteness

variable {C : Type u} [Bicategory.{w, v} C] [Bicategory.Strict C]

/-- Fiberwise completeness of `G`: every fiber `G.obj A` admits all least upper bounds with
respect to `G.instPartialOrder A`. -/
class HasCompleteFibers (G : StrictPosetFunctor.{w, v, u, u₂} C) : Prop where
  /-- Every subset of every fiber `G.obj A` has a least upper bound. -/
  exists_isLUB : ∀ (A : C) (s : Set (G.obj A)), ∃ b : G.obj A, IsLUB s b

/-- A poset-valued functor with all fiberwise joins also has all fiberwise meets. -/
lemma HasCompleteFibers.exists_isGLB {G : StrictPosetFunctor.{w, v, u, u₂} C}
    [HasCompleteFibers G] (A : C) (s : Set (G.obj A)) : ∃ b : G.obj A, IsGLB s b :=
  let ⟨b, hb⟩ := HasCompleteFibers.exists_isLUB (G := G) A (lowerBounds s)
  ⟨b, isLUB_lowerBounds.mp hb⟩

/-- Construct `HasCompleteFibers G` from fiberwise greatest lower bounds. -/
lemma HasCompleteFibers.of_exists_isGLB {G : StrictPosetFunctor.{w, v, u, u₂} C}
    (h : ∀ (A : C) (s : Set (G.obj A)), ∃ b : G.obj A, IsGLB s b) : HasCompleteFibers G where
  exists_isLUB A s := let ⟨b, hb⟩ := h A (upperBounds s); ⟨b, isGLB_upperBounds.mp hb⟩

/-- Construct `HasCompleteFibers G` from compatible fiberwise `SupSet` instances. -/
lemma HasCompleteFibers.of_supSet (G : StrictPosetFunctor.{w, v, u, u₂} C)
    [∀ A, SupSet (G.obj A)] (h : ∀ (A : C) (s : Set (G.obj A)), IsLUB s (sSup s)) :
    HasCompleteFibers G := ⟨fun A s ↦ ⟨sSup s, h A s⟩⟩

/-- Canonical `CompleteLattice` on `G.obj A` extending `G.instPartialOrder A` definitionally. -/
@[expose, instance_reducible]
noncomputable def fiberCompleteLattice (G : StrictPosetFunctor.{w, v, u, u₂} C)
    [HasCompleteFibers G] (A : C) : CompleteLattice (G.obj A) :=
  let : SupSet (G.obj A) := ⟨fun s ↦ Classical.choose (HasCompleteFibers.exists_isLUB A s)⟩
  completeLatticeOfSup (G.obj A) fun s ↦ Classical.choose_spec (HasCompleteFibers.exists_isLUB A s)

/-- Fiberwise least upper bound in `G.obj A`. -/
noncomputable def fiberSup (G : StrictPosetFunctor.{w, v, u, u₂} C)
    [HasCompleteFibers G] (A : C) (s : Set (G.obj A)) : G.obj A :=
  @sSup (G.obj A) (fiberCompleteLattice G A).toSupSet s

/-- Fiberwise greatest lower bound in `G.obj A`. -/
noncomputable def fiberInf (G : StrictPosetFunctor.{w, v, u, u₂} C)
    [HasCompleteFibers G] (A : C) (s : Set (G.obj A)) : G.obj A :=
  @sInf (G.obj A) (fiberCompleteLattice G A).toInfSet s

lemma isLUB_fiberSup (G : StrictPosetFunctor.{w, v, u, u₂} C) [HasCompleteFibers G]
    (A : C) (s : Set (G.obj A)) : IsLUB s (fiberSup G A s) :=
  @isLUB_sSup (G.obj A) (fiberCompleteLattice G A).toCompleteSemilatticeSup s
lemma isGLB_fiberInf (G : StrictPosetFunctor.{w, v, u, u₂} C) [HasCompleteFibers G]
    (A : C) (s : Set (G.obj A)) : IsGLB s (fiberInf G A s) :=
  @isGLB_sInf (G.obj A) (fiberCompleteLattice G A).toCompleteSemilatticeInf s

lemma fiberSup_eq_sSup (G : StrictPosetFunctor.{w, v, u, u₂} C) [HasCompleteFibers G]
    (A : C) [SupSet (G.obj A)] (hLUB : ∀ s : Set (G.obj A), IsLUB s (sSup s))
    (s : Set (G.obj A)) : fiberSup G A s = sSup s := (isLUB_fiberSup G A s).unique (hLUB s)
lemma fiberInf_eq_sInf (G : StrictPosetFunctor.{w, v, u, u₂} C) [HasCompleteFibers G]
    (A : C) [InfSet (G.obj A)] (hGLB : ∀ s : Set (G.obj A), IsGLB s (sInf s))
    (s : Set (G.obj A)) : fiberInf G A s = sInf s := (isGLB_fiberInf G A s).unique (hGLB s)

namespace CompleteFibers
/-- Scoped `CompleteLattice` instance on each fiber `G.obj A` from `HasCompleteFibers G`. -/
noncomputable scoped instance instFiberCompleteLattice
    (G : StrictPosetFunctor.{w, v, u, u₂} C)
    [HasCompleteFibers G] (A : C) : CompleteLattice (G.obj A) := fiberCompleteLattice G A
end CompleteFibers

/-- `G` preserves all joins on morphisms in `S`. -/
structure PreservesSupOn (G : StrictPosetFunctor.{w, v, u, u₂} C) (S : MorphismSet C) : Prop where
  /-- `G.map f` sends every least upper bound in `G.obj A` to a least upper bound in `G.obj B`. -/
  map_isLUB : ∀ {A B : C} {f : A ⟶ B}, S f → ∀ (s : Set (G.obj A)) (b : G.obj A),
    IsLUB s b → IsLUB (G.map f '' s) (G.map f b)

/-- `G` preserves all meets on morphisms in `S`. -/
structure PreservesInfOn (G : StrictPosetFunctor.{w, v, u, u₂} C) (S : MorphismSet C) : Prop where
  /-- `G.map f` sends every greatest lower bound in `G.obj A` to a greatest lower bound in
  `G.obj B`. -/
  map_isGLB : ∀ {A B : C} {f : A ⟶ B}, S f → ∀ (s : Set (G.obj A)) (b : G.obj A),
    IsGLB s b → IsGLB (G.map f '' s) (G.map f b)

/-- `G` preserves all nonempty meets on morphisms in `S`. -/
structure PreservesNonemptyInfOn (G : StrictPosetFunctor.{w, v, u, u₂} C)
    (S : MorphismSet C) : Prop where
  /-- `G.map f` sends every greatest lower bound of a nonempty subset of `G.obj A` to a greatest
  lower bound in `G.obj B`. -/
  map_isGLB : ∀ {A B : C} {f : A ⟶ B}, S f → ∀ (s : Set (G.obj A)), s.Nonempty →
    ∀ (b : G.obj A), IsGLB s b → IsGLB (G.map f '' s) (G.map f b)

variable {G : StrictPosetFunctor.{w, v, u, u₂} C} {S : MorphismSet C}

/-- Full meet preservation on `S` implies nonempty-meet preservation on `S`. -/
lemma PreservesInfOn.toNonempty (hInf : PreservesInfOn G S) : PreservesNonemptyInfOn G S :=
  ⟨fun hf s _ b hb ↦ hInf.map_isGLB hf s b hb⟩

lemma PreservesSupOn.map_fiberSup [HasCompleteFibers G] (hSup : PreservesSupOn G S)
    {A B : C} {f : A ⟶ B} (hf : S f) (s : Set (G.obj A)) :
    G.map f (fiberSup G A s) = fiberSup G B (G.map f '' s) :=
  (hSup.map_isLUB hf s _ (isLUB_fiberSup G A s)).unique (isLUB_fiberSup G B (G.map f '' s))

lemma PreservesInfOn.map_fiberInf [HasCompleteFibers G] (hInf : PreservesInfOn G S)
    {A B : C} {f : A ⟶ B} (hf : S f) (s : Set (G.obj A)) :
    G.map f (fiberInf G A s) = fiberInf G B (G.map f '' s) :=
  (hInf.map_isGLB hf s _ (isGLB_fiberInf G A s)).unique (isGLB_fiberInf G B (G.map f '' s))

lemma PreservesNonemptyInfOn.map_fiberInf [HasCompleteFibers G]
    (hInf : PreservesNonemptyInfOn G S) {A B : C} {f : A ⟶ B} (hf : S f)
    {s : Set (G.obj A)} (hs : s.Nonempty) :
    G.map f (fiberInf G A s) = fiberInf G B (G.map f '' s) :=
  (hInf.map_isGLB hf s hs _ (isGLB_fiberInf G A s)).unique (isGLB_fiberInf G B (G.map f '' s))

lemma PreservesSupOn.map_sSup (hSup : PreservesSupOn G S) {A B : C} {f : A ⟶ B} (hf : S f)
    [SupSet (G.obj A)] [SupSet (G.obj B)] (hA : ∀ s : Set (G.obj A), IsLUB s (sSup s))
    (hB : ∀ s : Set (G.obj B), IsLUB s (sSup s)) (s : Set (G.obj A)) :
    G.map f (sSup s) = sSup (G.map f '' s) :=
  (hSup.map_isLUB hf s _ (hA s)).unique (hB (G.map f '' s))

lemma PreservesSupOn.map_iSup (hSup : PreservesSupOn G S) {A B : C} {f : A ⟶ B} (hf : S f)
    [SupSet (G.obj A)] [SupSet (G.obj B)] (hA : ∀ s : Set (G.obj A), IsLUB s (sSup s))
    (hB : ∀ s : Set (G.obj B), IsLUB s (sSup s)) {ι : Sort*} (x : ι → G.obj A) :
    G.map f (⨆ i, x i) = ⨆ i, G.map f (x i) := by
  have h := hSup.map_sSup hf hA hB (Set.range x); rwa [← Set.range_comp] at h

lemma PreservesInfOn.map_sInf (hInf : PreservesInfOn G S) {A B : C} {f : A ⟶ B} (hf : S f)
    [InfSet (G.obj A)] [InfSet (G.obj B)] (hA : ∀ s : Set (G.obj A), IsGLB s (sInf s))
    (hB : ∀ s : Set (G.obj B), IsGLB s (sInf s)) (s : Set (G.obj A)) :
    G.map f (sInf s) = sInf (G.map f '' s) :=
  (hInf.map_isGLB hf s _ (hA s)).unique (hB (G.map f '' s))

lemma PreservesInfOn.map_iInf (hInf : PreservesInfOn G S) {A B : C} {f : A ⟶ B} (hf : S f)
    [InfSet (G.obj A)] [InfSet (G.obj B)] (hA : ∀ s : Set (G.obj A), IsGLB s (sInf s))
    (hB : ∀ s : Set (G.obj B), IsGLB s (sInf s)) {ι : Sort*} (x : ι → G.obj A) :
    G.map f (⨅ i, x i) = ⨅ i, G.map f (x i) := by
  have h := hInf.map_sInf hf hA hB (Set.range x); rwa [← Set.range_comp] at h

lemma PreservesNonemptyInfOn.map_sInf (hInf : PreservesNonemptyInfOn G S) {A B : C} {f : A ⟶ B}
    (hf : S f) [InfSet (G.obj A)] [InfSet (G.obj B)]
    (hA : ∀ s : Set (G.obj A), IsGLB s (sInf s))
    (hB : ∀ s : Set (G.obj B), IsGLB s (sInf s)) {s : Set (G.obj A)} (hs : s.Nonempty) :
    G.map f (sInf s) = sInf (G.map f '' s) :=
  (hInf.map_isGLB hf s hs _ (hA s)).unique (hB (G.map f '' s))

lemma PreservesNonemptyInfOn.map_iInf (hInf : PreservesNonemptyInfOn G S) {A B : C} {f : A ⟶ B}
    (hf : S f) [InfSet (G.obj A)] [InfSet (G.obj B)]
    (hA : ∀ s : Set (G.obj A), IsGLB s (sInf s))
    (hB : ∀ s : Set (G.obj B), IsGLB s (sInf s)) {ι : Sort*} [Nonempty ι] (x : ι → G.obj A) :
    G.map f (⨅ i, x i) = ⨅ i, G.map f (x i) := by
  have hne : (Set.range x).Nonempty := let ⟨i⟩ := ‹Nonempty ι›; ⟨x i, i, rfl⟩
  have h := hInf.map_sInf hf hA hB hne; rwa [← Set.range_comp] at h

lemma preservesSupOn_of_map_sSup [∀ A, SupSet (G.obj A)]
    (hLUB : ∀ A (s : Set (G.obj A)), IsLUB s (sSup s))
    (h : ∀ {A B : C} {f : A ⟶ B}, S f → ∀ s : Set (G.obj A),
      G.map f (sSup s) = sSup (G.map f '' s)) : PreservesSupOn G S :=
  ⟨fun hf s _ hb ↦ by rw [hb.unique (hLUB _ s), h hf s]; exact hLUB _ _⟩

lemma preservesInfOn_of_map_sInf [∀ A, InfSet (G.obj A)]
    (hGLB : ∀ A (s : Set (G.obj A)), IsGLB s (sInf s))
    (h : ∀ {A B : C} {f : A ⟶ B}, S f → ∀ s : Set (G.obj A),
      G.map f (sInf s) = sInf (G.map f '' s)) : PreservesInfOn G S :=
  ⟨fun hf s _ hb ↦ by rw [hb.unique (hGLB _ s), h hf s]; exact hGLB _ _⟩

lemma preservesNonemptyInfOn_of_map_sInf [∀ A, InfSet (G.obj A)]
    (hGLB : ∀ A (s : Set (G.obj A)), IsGLB s (sInf s))
    (h : ∀ {A B : C} {f : A ⟶ B}, S f → ∀ {s : Set (G.obj A)}, s.Nonempty →
      G.map f (sInf s) = sInf (G.map f '' s)) : PreservesNonemptyInfOn G S :=
  ⟨fun hf s hs _ hb ↦ by rw [hb.unique (hGLB _ s), h hf hs]; exact hGLB _ _⟩

/-- The empty collection of 1-morphisms in a bicategory `C`. -/
abbrev MorphismSet.empty (C : Type u) [Bicategory.{w, v} C] : MorphismSet C :=
  fun _ ↦ False

/-- Every poset-valued strict 2-functor vacuously preserves joins on the empty morphism set. -/
lemma preservesSupOn_empty : PreservesSupOn G (fun _ ↦ False) :=
  ⟨fun hf ↦ False.elim hf⟩

/-- Every poset-valued strict 2-functor vacuously preserves meets on the empty morphism set. -/
lemma preservesInfOn_empty : PreservesInfOn G (fun _ ↦ False) :=
  ⟨fun hf ↦ False.elim hf⟩

/-- Every poset-valued strict 2-functor vacuously preserves nonempty meets on the empty morphism
set. -/
lemma preservesNonemptyInfOn_empty : PreservesNonemptyInfOn G (fun _ ↦ False) :=
  ⟨fun hf ↦ False.elim hf⟩

end FiberCompleteness

section Completeness

variable {C : Type u} [Bicategory.{w, v} C] [Bicategory.Strict C]
variable {F : StrictPseudofunctor C Cat.{v₁, u₁}}
variable {G : StrictPosetFunctor.{w, v, u, u₂} C} [HasCompleteFibers G] {S : MorphismSet C}

section SupCompleteness
variable (hSup : PreservesSupOn G S)

/-- Pointwise join of general `S`-transformations when `G` preserves joins on `S`. -/
noncomputable def sigmaSup (T : Set (SigmaTrans F G S)) : SigmaTrans F G S where
  app A :=
    { obj := fun x ↦ fiberSup G A ((fun τ : SigmaTrans F G S ↦ (τ.app A).obj x) '' T)
      map := fun u ↦ homOfLE <| (isLUB_fiberSup G A _).2 <| by
        rintro _ ⟨τ, hτ, rfl⟩; exact (τ.app_mono u).trans ((isLUB_fiberSup G A _).1 ⟨τ, hτ, rfl⟩)
      map_id := fun _ ↦ Subsingleton.elim _ _
      map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
  strict_mem {A B f} hf x := by
    rw [hSup.map_fiberSup hf]; congr 1; ext z
    exact ⟨fun ⟨_, ⟨τ, hτ, rfl⟩, hz⟩ ↦ ⟨τ, hτ, by rw [← hz, τ.strict_mem hf x]⟩,
      fun ⟨τ, hτ, hz⟩ ↦ ⟨(τ.app A).obj x, ⟨τ, hτ, rfl⟩, by rw [τ.strict_mem hf x]; exact hz⟩⟩

@[simp]
lemma sigmaSup_app_obj (T : Set (SigmaTrans F G S)) (A : C) (x : F.obj A) :
    ((sigmaSup hSup T).app A).obj x =
      fiberSup G A ((fun τ : SigmaTrans F G S ↦ (τ.app A).obj x) '' T) := by rfl

lemma isLUB_sigmaSup_app_obj (T : Set (SigmaTrans F G S)) (A : C) (x : F.obj A) :
    IsLUB ((fun τ : SigmaTrans F G S ↦ (τ.app A).obj x) '' T) (((sigmaSup hSup T).app A).obj x) :=
  by rw [sigmaSup_app_obj]; exact isLUB_fiberSup G A _

lemma isLUB_sigmaSup (T : Set (SigmaTrans F G S)) : IsLUB T (sigmaSup hSup T) :=
  ⟨fun τ hτ A x ↦ (isLUB_sigmaSup_app_obj hSup T A x).1 ⟨τ, hτ, rfl⟩,
   fun _ hu A x ↦ (isLUB_sigmaSup_app_obj hSup T A x).2 <| fun _ ⟨_, hτ, h⟩ ↦ h ▸ hu hτ A x⟩

/-- Complete lattice on `[F, G]^S` with pointwise joins when `G` preserves joins on `S`. -/
@[instance_reducible]
noncomputable def completeLatticeSigma : CompleteLattice (SigmaTrans F G S) :=
  let : SupSet (SigmaTrans F G S) := ⟨sigmaSup hSup⟩
  completeLatticeOfSup (SigmaTrans F G S) (isLUB_sigmaSup hSup)

/-- Pointwise join of lax `S`-transformations when `G` preserves joins on `S`. -/
noncomputable def laxSup (T : Set (LaxSigmaTrans F G S)) : LaxSigmaTrans F G S where
  toSigmaTrans := sigmaSup hSup (LaxSigmaTrans.forget '' T)
  lax f x := by
    refine (isLUB_sigmaSup_app_obj hSup (LaxSigmaTrans.forget '' T) _ _).2 ?_
    rintro _ ⟨_, ⟨l, hl, rfl⟩, rfl⟩; simp only [LaxSigmaTrans.forget_app_obj]
    exact (l.lax f x).trans <| G.map_mono f <|
      (isLUB_sigmaSup_app_obj hSup (LaxSigmaTrans.forget '' T) _ _).1
        ⟨LaxSigmaTrans.forget l, ⟨l, hl, rfl⟩, LaxSigmaTrans.forget_app_obj l _ x⟩

@[simp]
lemma forget_laxSup (T : Set (LaxSigmaTrans F G S)) :
    LaxSigmaTrans.forget (laxSup hSup T) = sigmaSup hSup (LaxSigmaTrans.forget '' T) :=
  SigmaTrans.ext fun A x ↦ by simp [LaxSigmaTrans.forget_app_obj, laxSup]

lemma laxSup_app_obj (T : Set (LaxSigmaTrans F G S)) (A : C) (x : F.obj A) :
    ((laxSup hSup T).app A).obj x =
      fiberSup G A ((fun l : LaxSigmaTrans F G S ↦ (l.app A).obj x) '' T) := by
  rw [← LaxSigmaTrans.forget_app_obj, forget_laxSup, sigmaSup_app_obj]; congr 1; ext z; simp

lemma isLUB_laxSup_app_obj (T : Set (LaxSigmaTrans F G S)) (A : C) (x : F.obj A) :
    IsLUB ((fun l : LaxSigmaTrans F G S ↦ (l.app A).obj x) '' T) (((laxSup hSup T).app A).obj x) :=
  by rw [laxSup_app_obj]; exact isLUB_fiberSup G A _

lemma isLUB_laxSup (T : Set (LaxSigmaTrans F G S)) : IsLUB T (laxSup hSup T) :=
  ⟨fun l hl A x ↦ (isLUB_laxSup_app_obj hSup T A x).1 ⟨l, hl, rfl⟩,
   fun _ hu A x ↦ (isLUB_laxSup_app_obj hSup T A x).2 <| fun _ ⟨_, hl, h⟩ ↦ h ▸ hu hl A x⟩

/-- Complete lattice on `[F, G]_l^S` with pointwise joins when `G` preserves joins on `S`. -/
@[instance_reducible]
noncomputable def completeLatticeLax : CompleteLattice (LaxSigmaTrans F G S) :=
  let : SupSet (LaxSigmaTrans F G S) := ⟨laxSup hSup⟩
  completeLatticeOfSup (LaxSigmaTrans F G S) (isLUB_laxSup hSup)

/-- `U_l : [F, G]_l^S → [F, G]^S` preserves all `sSup` joins. -/
lemma LaxSigmaTrans.forget_sSup (T : Set (LaxSigmaTrans F G S)) :
    LaxSigmaTrans.forget (@sSup _ (completeLatticeLax hSup).toSupSet T) =
      @sSup _ (completeLatticeSigma hSup).toSupSet (LaxSigmaTrans.forget '' T) :=
  forget_laxSup hSup T

/-- `U_l : [F, G]_l^S → [F, G]^S` preserves all indexed joins `iSup`. -/
lemma LaxSigmaTrans.forget_iSup {ι : Sort*} (l : ι → LaxSigmaTrans F G S) :
    LaxSigmaTrans.forget (@iSup _ _ (completeLatticeLax hSup).toSupSet l) =
      @iSup _ _ (completeLatticeSigma hSup).toSupSet (fun i ↦ LaxSigmaTrans.forget (l i)) := by
  change LaxSigmaTrans.forget (laxSup hSup (Set.range l)) =
    sigmaSup hSup (Set.range (fun i ↦ LaxSigmaTrans.forget (l i)))
  rw [forget_laxSup, ← Set.range_comp]; rfl

include hSup in
/-- `U_l : [F, G]_l^S → [F, G]^S` preserves all least upper bounds. -/
lemma LaxSigmaTrans.isLUB_forget_image (T : Set (LaxSigmaTrans F G S))
    {l : LaxSigmaTrans F G S} (hl : IsLUB T l) :
    IsLUB (LaxSigmaTrans.forget '' T) (LaxSigmaTrans.forget l) := by
  rw [hl.unique (isLUB_laxSup hSup T), forget_laxSup]
  exact isLUB_sigmaSup hSup (LaxSigmaTrans.forget '' T)

end SupCompleteness

section InfCompleteness

/-- `[F, G]^S` has a colax top element: a colax `S`-transformation dominating every general
`S`-transformation in `[F, G]^S`. -/
def HasColaxTop (F : StrictPseudofunctor C Cat.{v₁, u₁})
    (G : StrictPosetFunctor.{w, v, u, u₂} C) (S : MorphismSet C) : Prop :=
  ∃ top : ColaxSigmaTrans F G S, ∀ τ : SigmaTrans F G S, τ ≤ ColaxSigmaTrans.forget top

omit [HasCompleteFibers G] in
lemma hasColaxTop_iff :
    HasColaxTop F G S ↔
      ∃ top : ColaxSigmaTrans F G S, ∀ τ : SigmaTrans F G S, τ ≤ ColaxSigmaTrans.forget top :=
  Iff.rfl

omit [HasCompleteFibers G] in
/-- Construct `HasColaxTop F G S` from an explicit colax `S`-transformation dominating all
general `S`-transformations. -/
lemma HasColaxTop.of_top (top : ColaxSigmaTrans F G S)
    (htop : ∀ τ : SigmaTrans F G S, τ ≤ ColaxSigmaTrans.forget top) : HasColaxTop F G S :=
  ⟨top, htop⟩

private noncomputable def fiberTopColax (hInf : PreservesInfOn G S) : ColaxSigmaTrans F G S where
  app A :=
    { obj := fun _ ↦ fiberInf G A ∅
      map := fun _ ↦ homOfLE le_rfl
      map_id := fun _ ↦ Subsingleton.elim _ _
      map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
  strict_mem hf _ := by rw [hInf.map_fiberInf hf ∅, Set.image_empty]
  colax _ _ := (isGLB_fiberInf G _ ∅).2 (by simp)

/-- Full meet preservation on `S` yields a colax top element of `[F, G]^S`, given pointwise by the
fiberwise top `fiberInf G A ∅`. -/
lemma PreservesInfOn.hasColaxTop (hInf : PreservesInfOn G S) : HasColaxTop F G S :=
  ⟨fiberTopColax hInf, fun _ A _ ↦ by
    rw [ColaxSigmaTrans.forget_app_obj]
    exact (isGLB_fiberInf G A ∅).2 (by simp)⟩

private noncomputable def sigmaInfNonempty (hInf : PreservesNonemptyInfOn G S)
    (T : Set (SigmaTrans F G S)) (hT : T.Nonempty) : SigmaTrans F G S where
  app A :=
    { obj := fun x ↦ fiberInf G A ((fun τ : SigmaTrans F G S ↦ (τ.app A).obj x) '' T)
      map := fun {x _} u ↦ homOfLE <| (isGLB_fiberInf G A _).2 <| by
        rintro _ ⟨τ, hτ, rfl⟩
        have hlb : fiberInf G A ((fun τ' : SigmaTrans F G S ↦ (τ'.app A).obj x) '' T) ≤
            (τ.app A).obj x := (isGLB_fiberInf G A _).1 ⟨τ, hτ, rfl⟩
        exact hlb.trans (τ.app_mono u)
      map_id := fun _ ↦ Subsingleton.elim _ _
      map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
  strict_mem {A B f} hf x := by
    rw [hInf.map_fiberInf hf (hT.image _)]; congr 1; ext z
    exact ⟨fun ⟨_, ⟨τ, hτ, rfl⟩, hz⟩ ↦ ⟨τ, hτ, by rw [← hz, τ.strict_mem hf x]⟩,
      fun ⟨τ, hτ, hz⟩ ↦ ⟨(τ.app A).obj x, ⟨τ, hτ, rfl⟩, by rw [τ.strict_mem hf x]; exact hz⟩⟩

private noncomputable def colaxInfNonempty (hInf : PreservesNonemptyInfOn G S)
    (T : Set (ColaxSigmaTrans F G S)) (hT : T.Nonempty) : ColaxSigmaTrans F G S where
  toSigmaTrans := sigmaInfNonempty hInf (ColaxSigmaTrans.forget '' T) (hT.image _)
  colax {A _} f x := by
    refine (isGLB_fiberInf G _ _).2 ?_
    rintro _ ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩; simp only [ColaxSigmaTrans.forget_app_obj]
    have hlb :
        fiberInf G A ((fun τ : SigmaTrans F G S ↦ (τ.app A).obj x) ''
          (ColaxSigmaTrans.forget '' T)) ≤ (σ.app A).obj x :=
      (isGLB_fiberInf G A _).1
        ⟨ColaxSigmaTrans.forget σ, ⟨σ, hσ, rfl⟩, ColaxSigmaTrans.forget_app_obj σ A x⟩
    exact (G.map_mono f hlb).trans (σ.colax f x)

variable (hInf : PreservesNonemptyInfOn G S) (hTop : HasColaxTop F G S)

/-- Meet of general `S`-transformations when `G` preserves nonempty meets on `S` and `[F, G]^S`
has a colax top element (pointwise for nonempty sets, and the colax top element for `∅`). -/
noncomputable def sigmaInf (T : Set (SigmaTrans F G S)) : SigmaTrans F G S := by
  classical
  exact if hT : T.Nonempty then sigmaInfNonempty hInf T hT else ColaxSigmaTrans.forget hTop.choose

@[simp]
lemma sigmaInf_app_obj (T : Set (SigmaTrans F G S)) (hT : T.Nonempty) (A : C) (x : F.obj A) :
    ((sigmaInf hInf hTop T).app A).obj x =
      fiberInf G A ((fun τ : SigmaTrans F G S ↦ (τ.app A).obj x) '' T) := by
  simp only [sigmaInf]
  split_ifs
  rfl

lemma isGLB_sigmaInf_app_obj (T : Set (SigmaTrans F G S)) (hT : T.Nonempty) (A : C)
    (x : F.obj A) :
    IsGLB ((fun τ : SigmaTrans F G S ↦ (τ.app A).obj x) '' T)
      (((sigmaInf hInf hTop T).app A).obj x) := by
  rw [sigmaInf_app_obj hInf hTop T hT]; exact isGLB_fiberInf G A _

lemma isGLB_sigmaInf (T : Set (SigmaTrans F G S)) : IsGLB T (sigmaInf hInf hTop T) := by
  by_cases hT : T.Nonempty
  · exact ⟨fun τ hτ A x ↦ (isGLB_sigmaInf_app_obj hInf hTop T hT A x).1 ⟨τ, hτ, rfl⟩,
      fun _ hu A x ↦ (isGLB_sigmaInf_app_obj hInf hTop T hT A x).2 <|
        fun _ ⟨_, hτ, h⟩ ↦ h ▸ hu hτ A x⟩
  · refine ⟨fun τ hτ ↦ False.elim (hT ⟨τ, hτ⟩), fun u _ ↦ ?_⟩
    simp only [sigmaInf]
    split_ifs
    exact hTop.choose_spec u

lemma sigmaInf_app_obj_of_preservesInfOn (hInf' : PreservesInfOn G S)
    (T : Set (SigmaTrans F G S)) (A : C) (x : F.obj A) :
    ((sigmaInf hInf'.toNonempty hInf'.hasColaxTop T).app A).obj x =
      fiberInf G A ((fun τ : SigmaTrans F G S ↦ (τ.app A).obj x) '' T) := by
  by_cases hT : T.Nonempty
  · exact sigmaInf_app_obj hInf'.toNonempty hInf'.hasColaxTop T hT A x
  · rw [Set.not_nonempty_iff_eq_empty.mp hT, Set.image_empty]
    refine le_antisymm ((isGLB_fiberInf G A ∅).2 (by simp)) ?_
    have hle : ColaxSigmaTrans.forget (fiberTopColax (F := F) hInf') ≤
        sigmaInf hInf'.toNonempty hInf'.hasColaxTop ∅ :=
      (isGLB_sigmaInf hInf'.toNonempty hInf'.hasColaxTop ∅).2 (by simp)
    simpa [ColaxSigmaTrans.forget_app_obj, fiberTopColax] using hle A x

lemma isGLB_sigmaInf_app_obj_of_preservesInfOn (hInf' : PreservesInfOn G S)
    (T : Set (SigmaTrans F G S)) (A : C) (x : F.obj A) :
    IsGLB ((fun τ : SigmaTrans F G S ↦ (τ.app A).obj x) '' T)
      (((sigmaInf hInf'.toNonempty hInf'.hasColaxTop T).app A).obj x) := by
  rw [sigmaInf_app_obj_of_preservesInfOn hInf' T A x]; exact isGLB_fiberInf G A _

/-- Complete lattice on `[F, G]^S` with meets when `G` preserves nonempty meets on `S` and
`[F, G]^S` has a colax top element. -/
@[instance_reducible]
noncomputable def completeLatticeSigmaOfInf : CompleteLattice (SigmaTrans F G S) :=
  let : InfSet (SigmaTrans F G S) := ⟨sigmaInf hInf hTop⟩
  completeLatticeOfInf (SigmaTrans F G S) (isGLB_sigmaInf hInf hTop)

/-- Meet of colax `S`-transformations when `G` preserves nonempty meets on `S` and `[F, G]^S`
has a colax top element. -/
noncomputable def colaxInf (T : Set (ColaxSigmaTrans F G S)) : ColaxSigmaTrans F G S := by
  classical
  exact if hT : T.Nonempty then colaxInfNonempty hInf T hT else hTop.choose

@[simp]
lemma forget_colaxInf (T : Set (ColaxSigmaTrans F G S)) :
    ColaxSigmaTrans.forget (colaxInf hInf hTop T) =
      sigmaInf hInf hTop (ColaxSigmaTrans.forget '' T) := by
  simp only [colaxInf, sigmaInf]
  split_ifs with h₁ h₂ h₂
  · exact SigmaTrans.ext fun A x ↦ by
      simp [ColaxSigmaTrans.forget_app_obj, colaxInfNonempty, sigmaInfNonempty]
  · exact False.elim (h₂ (h₁.image _))
  · exact False.elim (h₁ (Set.Nonempty.of_image h₂))
  · rfl

lemma colaxInf_app_obj (T : Set (ColaxSigmaTrans F G S)) (hT : T.Nonempty) (A : C)
    (x : F.obj A) :
    ((colaxInf hInf hTop T).app A).obj x =
      fiberInf G A ((fun σ : ColaxSigmaTrans F G S ↦ (σ.app A).obj x) '' T) := by
  rw [← ColaxSigmaTrans.forget_app_obj, forget_colaxInf,
    sigmaInf_app_obj hInf hTop _ (hT.image _)]
  congr 1; ext z; simp

lemma isGLB_colaxInf_app_obj (T : Set (ColaxSigmaTrans F G S)) (hT : T.Nonempty) (A : C)
    (x : F.obj A) :
    IsGLB ((fun σ : ColaxSigmaTrans F G S ↦ (σ.app A).obj x) '' T)
      (((colaxInf hInf hTop T).app A).obj x) := by
  rw [colaxInf_app_obj hInf hTop T hT]; exact isGLB_fiberInf G A _

lemma colaxInf_app_obj_of_preservesInfOn (hInf' : PreservesInfOn G S)
    (T : Set (ColaxSigmaTrans F G S)) (A : C) (x : F.obj A) :
    ((colaxInf hInf'.toNonempty hInf'.hasColaxTop T).app A).obj x =
      fiberInf G A ((fun σ : ColaxSigmaTrans F G S ↦ (σ.app A).obj x) '' T) := by
  rw [← ColaxSigmaTrans.forget_app_obj, forget_colaxInf,
    sigmaInf_app_obj_of_preservesInfOn hInf']
  congr 1; ext z; simp

lemma isGLB_colaxInf_app_obj_of_preservesInfOn (hInf' : PreservesInfOn G S)
    (T : Set (ColaxSigmaTrans F G S)) (A : C) (x : F.obj A) :
    IsGLB ((fun σ : ColaxSigmaTrans F G S ↦ (σ.app A).obj x) '' T)
      (((colaxInf hInf'.toNonempty hInf'.hasColaxTop T).app A).obj x) := by
  rw [colaxInf_app_obj_of_preservesInfOn hInf' T A x]; exact isGLB_fiberInf G A _

lemma isGLB_colaxInf (T : Set (ColaxSigmaTrans F G S)) : IsGLB T (colaxInf hInf hTop T) := by
  refine ⟨fun σ hσ ↦ ?_, fun u hu ↦ ?_⟩
  · rw [← ColaxSigmaTrans.forget_le_iff, forget_colaxInf]
    exact (isGLB_sigmaInf hInf hTop _).1 ⟨σ, hσ, rfl⟩
  · rw [← ColaxSigmaTrans.forget_le_iff, forget_colaxInf]
    exact (isGLB_sigmaInf hInf hTop _).2 fun _ ⟨σ, hσ, h⟩ ↦
      h ▸ ColaxSigmaTrans.forget.monotone (hu hσ)

/-- Complete lattice on `[F, G]_c^S` with meets when `G` preserves nonempty meets on `S` and
`[F, G]^S` has a colax top element. -/
@[instance_reducible]
noncomputable def completeLatticeColax : CompleteLattice (ColaxSigmaTrans F G S) :=
  let : InfSet (ColaxSigmaTrans F G S) := ⟨colaxInf hInf hTop⟩
  completeLatticeOfInf (ColaxSigmaTrans F G S) (isGLB_colaxInf hInf hTop)

/-- `U_c : [F, G]_c^S → [F, G]^S` preserves all `sInf` meets. -/
lemma ColaxSigmaTrans.forget_sInf (T : Set (ColaxSigmaTrans F G S)) :
    ColaxSigmaTrans.forget (@sInf _ (completeLatticeColax hInf hTop).toInfSet T) =
      @sInf _ (completeLatticeSigmaOfInf hInf hTop).toInfSet (ColaxSigmaTrans.forget '' T) :=
  forget_colaxInf hInf hTop T

/-- `U_c : [F, G]_c^S → [F, G]^S` preserves all indexed meets `iInf`. -/
lemma ColaxSigmaTrans.forget_iInf {ι : Sort*} (σ : ι → ColaxSigmaTrans F G S) :
    ColaxSigmaTrans.forget (@iInf _ _ (completeLatticeColax hInf hTop).toInfSet σ) =
      @iInf _ _ (completeLatticeSigmaOfInf hInf hTop).toInfSet
        (fun i ↦ ColaxSigmaTrans.forget (σ i)) := by
  change ColaxSigmaTrans.forget (colaxInf hInf hTop (Set.range σ)) =
    sigmaInf hInf hTop (Set.range (fun i ↦ ColaxSigmaTrans.forget (σ i)))
  rw [forget_colaxInf, ← Set.range_comp]; rfl

include hInf hTop in
/-- `U_c : [F, G]_c^S → [F, G]^S` preserves all greatest lower bounds. -/
lemma ColaxSigmaTrans.isGLB_forget_image (T : Set (ColaxSigmaTrans F G S))
    {σ : ColaxSigmaTrans F G S} (hσ : IsGLB T σ) :
    IsGLB (ColaxSigmaTrans.forget '' T) (ColaxSigmaTrans.forget σ) := by
  rw [hσ.unique (isGLB_colaxInf hInf hTop T), forget_colaxInf]
  exact isGLB_sigmaInf hInf hTop (ColaxSigmaTrans.forget '' T)

end InfCompleteness
end Completeness

section AdjunctionsAndMonads

variable {C : Type u} [Bicategory.{w, v} C] [Bicategory.Strict C]
variable {F : StrictPseudofunctor C Cat.{v₁, u₁}}
variable {G : StrictPosetFunctor.{w, v, u, u₂} C} {S : MorphismSet C}

lemma forget_toLax_eq_forget_toColax (τ : StrictPosetTrans F G) :
    LaxSigmaTrans.forget (StrictPosetTrans.toLax S τ) =
      ColaxSigmaTrans.forget (StrictPosetTrans.toColax S τ) :=
  SigmaTrans.ext fun _ _ ↦ by simp

variable [HasCompleteFibers G]

/-- Right adjoint `R_l : [F, G]^S → [F, G]_l^S` to `U_l`, sending `τ` to `⨆ { l | U_l l ≤ τ }`. -/
noncomputable def rightAdjointLax (hSup : PreservesSupOn G S) :
    SigmaTrans F G S →o LaxSigmaTrans F G S where
  toFun τ := laxSup hSup { l : LaxSigmaTrans F G S | LaxSigmaTrans.forget l ≤ τ }
  monotone' _ _ h := (isLUB_laxSup hSup _).2 fun _ hl ↦ (isLUB_laxSup hSup _).1 (hl.trans h)

lemma rightAdjointLax_apply (hSup : PreservesSupOn G S) (τ : SigmaTrans F G S) :
    rightAdjointLax hSup τ =
      laxSup hSup { l : LaxSigmaTrans F G S | LaxSigmaTrans.forget l ≤ τ } := by rfl

/-- `U_l ⊣ R_l`: `rightAdjointLax` is right adjoint to `LaxSigmaTrans.forget`. -/
theorem gc_forget_rightAdjointLax (hSup : PreservesSupOn G S) :
    GaloisConnection (LaxSigmaTrans.forget (F := F) (G := G) (S := S)) (rightAdjointLax hSup) := by
  intro l τ
  refine ⟨fun h ↦ (isLUB_laxSup hSup _).1 h, fun h ↦ (LaxSigmaTrans.forget.monotone h).trans ?_⟩
  rw [show LaxSigmaTrans.forget (rightAdjointLax hSup τ) =
      sigmaSup hSup (LaxSigmaTrans.forget '' { l' | LaxSigmaTrans.forget l' ≤ τ }) from
    forget_laxSup hSup _]
  exact (isLUB_sigmaSup hSup _).2 fun _ ⟨_, hl', he⟩ ↦ he ▸ hl'

lemma rightAdjointLax_eq_of_gc (hSup : PreservesSupOn G S)
    {R : SigmaTrans F G S → LaxSigmaTrans F G S}
    (hgc : GaloisConnection (LaxSigmaTrans.forget (F := F) (G := G) (S := S)) R)
    (τ : SigmaTrans F G S) : rightAdjointLax hSup τ = R τ :=
  (gc_forget_rightAdjointLax hSup).u_unique hgc fun _ ↦ rfl

@[simp]
theorem rightAdjointLax_forget (hSup : PreservesSupOn G S) (l : LaxSigmaTrans F G S) :
    rightAdjointLax hSup (LaxSigmaTrans.forget l) = l :=
  le_antisymm (LaxSigmaTrans.forget_le_iff.mp ((gc_forget_rightAdjointLax hSup).l_u_le _))
    ((gc_forget_rightAdjointLax hSup l (LaxSigmaTrans.forget l)).mp le_rfl)

/-- Left adjoint `L_c : [F, G]^S → [F, G]_c^S` to `U_c`, sending `τ` to `⨅ { σ | τ ≤ U_c σ }`. -/
noncomputable def leftAdjointColax (hInf : PreservesNonemptyInfOn G S) (hTop : HasColaxTop F G S) :
    SigmaTrans F G S →o ColaxSigmaTrans F G S where
  toFun τ := colaxInf hInf hTop { σ : ColaxSigmaTrans F G S | τ ≤ ColaxSigmaTrans.forget σ }
  monotone' _ _ h :=
    (isGLB_colaxInf hInf hTop _).2 fun _ hσ ↦ (isGLB_colaxInf hInf hTop _).1 (h.trans hσ)

lemma leftAdjointColax_apply (hInf : PreservesNonemptyInfOn G S) (hTop : HasColaxTop F G S)
    (τ : SigmaTrans F G S) :
    leftAdjointColax hInf hTop τ =
      colaxInf hInf hTop { σ : ColaxSigmaTrans F G S | τ ≤ ColaxSigmaTrans.forget σ } := by rfl

/-- `L_c ⊣ U_c`: `leftAdjointColax` is left adjoint to `ColaxSigmaTrans.forget`. -/
theorem gc_leftAdjointColax_forget (hInf : PreservesNonemptyInfOn G S) (hTop : HasColaxTop F G S) :
    GaloisConnection (leftAdjointColax (F := F) (G := G) (S := S) hInf hTop)
      ColaxSigmaTrans.forget := by
  intro τ σ
  refine ⟨fun h ↦ le_trans ?_ (ColaxSigmaTrans.forget.monotone h),
    fun h ↦ (isGLB_colaxInf hInf hTop _).1 h⟩
  rw [show ColaxSigmaTrans.forget (leftAdjointColax hInf hTop τ) =
      sigmaInf hInf hTop (ColaxSigmaTrans.forget '' { σ' | τ ≤ ColaxSigmaTrans.forget σ' }) from
    forget_colaxInf hInf hTop _]
  exact (isGLB_sigmaInf hInf hTop _).2 fun _ ⟨_, hσ', he⟩ ↦ he ▸ hσ'

lemma leftAdjointColax_eq_of_gc (hInf : PreservesNonemptyInfOn G S) (hTop : HasColaxTop F G S)
    {L : SigmaTrans F G S → ColaxSigmaTrans F G S}
    (hgc : GaloisConnection L (ColaxSigmaTrans.forget (F := F) (G := G) (S := S)))
    (τ : SigmaTrans F G S) : leftAdjointColax hInf hTop τ = L τ :=
  (gc_leftAdjointColax_forget hInf hTop).l_unique hgc fun _ ↦ rfl

@[simp]
theorem leftAdjointColax_forget (hInf : PreservesNonemptyInfOn G S) (hTop : HasColaxTop F G S)
    (σ : ColaxSigmaTrans F G S) : leftAdjointColax hInf hTop (ColaxSigmaTrans.forget σ) = σ :=
  le_antisymm ((gc_leftAdjointColax_forget hInf hTop (ColaxSigmaTrans.forget σ) σ).mpr le_rfl)
    (ColaxSigmaTrans.forget_le_iff.mp ((gc_leftAdjointColax_forget hInf hTop).le_u_l _))

/-- Colaxification `λ ↦ L_c (U_l λ)` from lax to colax `S`-transformations. -/
noncomputable def laxBar (hInf : PreservesNonemptyInfOn G S) (hTop : HasColaxTop F G S) :
    LaxSigmaTrans F G S →o ColaxSigmaTrans F G S :=
  (leftAdjointColax hInf hTop).comp LaxSigmaTrans.forget
/-- Laxification `σ ↦ R_l (U_c σ)` from colax to lax `S`-transformations. -/
noncomputable def colaxUnder (hSup : PreservesSupOn G S) :
    ColaxSigmaTrans F G S →o LaxSigmaTrans F G S :=
  (rightAdjointLax hSup).comp ColaxSigmaTrans.forget

lemma laxBar_apply (hInf : PreservesNonemptyInfOn G S) (hTop : HasColaxTop F G S)
    (l : LaxSigmaTrans F G S) :
    laxBar hInf hTop l = leftAdjointColax hInf hTop (LaxSigmaTrans.forget l) := by rfl
lemma colaxUnder_apply (hSup : PreservesSupOn G S) (σ : ColaxSigmaTrans F G S) :
    colaxUnder hSup σ = rightAdjointLax hSup (ColaxSigmaTrans.forget σ) := by rfl

lemma laxBar_le_iff (hInf : PreservesNonemptyInfOn G S) (hTop : HasColaxTop F G S)
    (l : LaxSigmaTrans F G S) (σ : ColaxSigmaTrans F G S) :
    laxBar hInf hTop l ≤ σ ↔ LaxSigmaTrans.forget l ≤ ColaxSigmaTrans.forget σ :=
  gc_leftAdjointColax_forget hInf hTop (LaxSigmaTrans.forget l) σ

lemma le_colaxUnder_iff (hSup : PreservesSupOn G S) (l : LaxSigmaTrans F G S)
    (σ : ColaxSigmaTrans F G S) :
    l ≤ colaxUnder hSup σ ↔ LaxSigmaTrans.forget l ≤ ColaxSigmaTrans.forget σ :=
  (gc_forget_rightAdjointLax hSup l (ColaxSigmaTrans.forget σ)).symm

/-- `laxBar ⊣ colaxUnder`: composite adjunction between `[F, G]_l^S` and `[F, G]_c^S`. -/
theorem gc_laxBar_colaxUnder (hSup : PreservesSupOn G S) (hInf : PreservesNonemptyInfOn G S)
    (hTop : HasColaxTop F G S) :
    GaloisConnection (laxBar (F := F) (G := G) (S := S) hInf hTop) (colaxUnder hSup) :=
  (gc_forget_rightAdjointLax hSup).compose (gc_leftAdjointColax_forget hInf hTop)

lemma laxBar_eq_of_gc (hSup : PreservesSupOn G S) (hInf : PreservesNonemptyInfOn G S)
    (hTop : HasColaxTop F G S) {L : LaxSigmaTrans F G S → ColaxSigmaTrans F G S}
    (hgc : GaloisConnection L (colaxUnder hSup)) (l : LaxSigmaTrans F G S) :
    laxBar hInf hTop l = L l :=
  (gc_laxBar_colaxUnder hSup hInf hTop).l_unique hgc fun _ ↦ rfl

@[simp]
lemma laxBar_toLax (hInf : PreservesNonemptyInfOn G S) (hTop : HasColaxTop F G S)
    (τ : StrictPosetTrans F G) :
    laxBar hInf hTop (StrictPosetTrans.toLax S τ) = StrictPosetTrans.toColax S τ := by
  rw [laxBar_apply, forget_toLax_eq_forget_toColax, leftAdjointColax_forget]
@[simp]
lemma colaxUnder_toColax (hSup : PreservesSupOn G S) (τ : StrictPosetTrans F G) :
    colaxUnder hSup (StrictPosetTrans.toColax S τ) = StrictPosetTrans.toLax S τ := by
  rw [colaxUnder_apply, ← forget_toLax_eq_forget_toColax, rightAdjointLax_forget]

section MonadComonad
variable (hSup : PreservesSupOn G S) (hInf : PreservesNonemptyInfOn G S) (hTop : HasColaxTop F G S)

/-- Closure monad `T = colaxUnder ∘ laxBar` on `[F, G]_l^S`. -/
noncomputable def laxMonad : LaxSigmaTrans F G S →o LaxSigmaTrans F G S :=
  (colaxUnder hSup).comp (laxBar hInf hTop)
/-- Interior comonad `S = laxBar ∘ colaxUnder` on `[F, G]_c^S`. -/
noncomputable def colaxComonad : ColaxSigmaTrans F G S →o ColaxSigmaTrans F G S :=
  (laxBar hInf hTop).comp (colaxUnder hSup)

lemma laxMonad_apply (l : LaxSigmaTrans F G S) :
    laxMonad hSup hInf hTop l = colaxUnder hSup (laxBar hInf hTop l) := by rfl
lemma colaxComonad_apply (σ : ColaxSigmaTrans F G S) :
    colaxComonad hSup hInf hTop σ = laxBar hInf hTop (colaxUnder hSup σ) := by rfl
lemma le_laxMonad (l : LaxSigmaTrans F G S) : l ≤ laxMonad hSup hInf hTop l :=
  (gc_laxBar_colaxUnder hSup hInf hTop).le_u_l l
lemma colaxComonad_le (σ : ColaxSigmaTrans F G S) : colaxComonad hSup hInf hTop σ ≤ σ :=
  (gc_laxBar_colaxUnder hSup hInf hTop).l_u_le σ

@[simp]
lemma laxBar_colaxUnder_laxBar (l : LaxSigmaTrans F G S) :
    laxBar hInf hTop (colaxUnder hSup (laxBar hInf hTop l)) = laxBar hInf hTop l :=
  (gc_laxBar_colaxUnder hSup hInf hTop).l_u_l_eq_l l
@[simp]
lemma colaxUnder_laxBar_colaxUnder (σ : ColaxSigmaTrans F G S) :
    colaxUnder hSup (laxBar hInf hTop (colaxUnder hSup σ)) = colaxUnder hSup σ :=
  (gc_laxBar_colaxUnder hSup hInf hTop).u_l_u_eq_u σ
@[simp]
lemma laxMonad_idem (l : LaxSigmaTrans F G S) :
    laxMonad hSup hInf hTop (laxMonad hSup hInf hTop l) = laxMonad hSup hInf hTop l := by
  rw [laxMonad_apply, laxMonad_apply, laxBar_colaxUnder_laxBar]
@[simp]
lemma colaxComonad_idem (σ : ColaxSigmaTrans F G S) :
    colaxComonad hSup hInf hTop (colaxComonad hSup hInf hTop σ) =
      colaxComonad hSup hInf hTop σ := by
  rw [colaxComonad_apply, colaxComonad_apply, colaxUnder_laxBar_colaxUnder]
@[simp]
lemma laxMonad_toLax (τ : StrictPosetTrans F G) :
    laxMonad hSup hInf hTop (StrictPosetTrans.toLax S τ) = StrictPosetTrans.toLax S τ := by
  rw [laxMonad_apply, laxBar_toLax, colaxUnder_toColax]
@[simp]
lemma colaxComonad_toColax (τ : StrictPosetTrans F G) :
    colaxComonad hSup hInf hTop (StrictPosetTrans.toColax S τ) =
      StrictPosetTrans.toColax S τ := by
  rw [colaxComonad_apply, colaxUnder_toColax, laxBar_toLax]

/-- Algebra condition for the idempotent monad `T = laxMonad` on `[F, G]_l^S`. -/
def IsLaxMonadAlgebra (l : LaxSigmaTrans F G S) : Prop := laxMonad hSup hInf hTop l = l
/-- Coalgebra condition for the idempotent comonad `S = colaxComonad` on `[F, G]_c^S`. -/
def IsColaxComonadCoalgebra (σ : ColaxSigmaTrans F G S) : Prop :=
  colaxComonad hSup hInf hTop σ = σ

lemma isLaxMonadAlgebra_iff (l : LaxSigmaTrans F G S) :
    IsLaxMonadAlgebra hSup hInf hTop l ↔ laxMonad hSup hInf hTop l = l := Iff.rfl
lemma isColaxComonadCoalgebra_iff (σ : ColaxSigmaTrans F G S) :
    IsColaxComonadCoalgebra hSup hInf hTop σ ↔ colaxComonad hSup hInf hTop σ = σ := Iff.rfl

lemma isLaxMonadAlgebra_iff_le (l : LaxSigmaTrans F G S) :
    IsLaxMonadAlgebra hSup hInf hTop l ↔ laxMonad hSup hInf hTop l ≤ l :=
  ⟨fun h ↦ h.le, fun h ↦ le_antisymm h (le_laxMonad hSup hInf hTop l)⟩
lemma isColaxComonadCoalgebra_iff_le (σ : ColaxSigmaTrans F G S) :
    IsColaxComonadCoalgebra hSup hInf hTop σ ↔ σ ≤ colaxComonad hSup hInf hTop σ :=
  ⟨fun h ↦ h.ge, fun h ↦ le_antisymm (colaxComonad_le hSup hInf hTop σ) h⟩

end MonadComonad
end AdjunctionsAndMonads

section Strictness

variable {C : Type u} [Bicategory.{w, v} C] [Bicategory.Strict C]
variable {F : StrictPseudofunctor C Cat.{v₁, u₁}}
variable {G : StrictPosetFunctor.{w, v, u, u₂} C} {S : MorphismSet C}

/-- A lax `S`-transformation is strict if `G f (l_A x) = l_B (F f x)` for all 1-morphisms `f`. -/
def IsStrictLax (l : LaxSigmaTrans F G S) : Prop :=
  ∀ {A B : C} (f : A ⟶ B) (x : F.obj A),
    G.map f ((l.app A).obj x) = (l.app B).obj ((F.map f).toFunctor.obj x)

/-- A colax `S`-transformation is strict if `G f (σ_A x) = σ_B (F f x)` for all 1-morphisms `f`.
-/
def IsStrictColax (σ : ColaxSigmaTrans F G S) : Prop :=
  ∀ {A B : C} (f : A ⟶ B) (x : F.obj A),
    G.map f ((σ.app A).obj x) = (σ.app B).obj ((F.map f).toFunctor.obj x)

lemma isStrictLax_iff (l : LaxSigmaTrans F G S) :
    IsStrictLax l ↔
      ∀ {A B : C} (f : A ⟶ B) (x : F.obj A),
        G.map f ((l.app A).obj x) = (l.app B).obj ((F.map f).toFunctor.obj x) :=
  Iff.rfl

lemma isStrictColax_iff (σ : ColaxSigmaTrans F G S) :
    IsStrictColax σ ↔
      ∀ {A B : C} (f : A ⟶ B) (x : F.obj A),
        G.map f ((σ.app A).obj x) = (σ.app B).obj ((F.map f).toFunctor.obj x) :=
  Iff.rfl

lemma StrictPosetTrans.toLax_injective :
    Function.Injective (StrictPosetTrans.toLax (F := F) (G := G) S) := fun _ _ h ↦
  StrictPosetTrans.ext fun A x ↦ by simpa using congrArg (fun l ↦ (l.app A).obj x) h
lemma StrictPosetTrans.toColax_injective :
    Function.Injective (StrictPosetTrans.toColax (F := F) (G := G) S) := fun _ _ h ↦
  StrictPosetTrans.ext fun A x ↦ by simpa using congrArg (fun σ ↦ (σ.app A).obj x) h

/-- Promote a strict lax `S`-transformation to a `StrictPosetTrans`. -/
def LaxSigmaTrans.toStrict (l : LaxSigmaTrans F G S) (hl : IsStrictLax l) :
    StrictPosetTrans F G := ⟨l.app, hl⟩
/-- Promote a strict colax `S`-transformation to a `StrictPosetTrans`. -/
def ColaxSigmaTrans.toStrict (σ : ColaxSigmaTrans F G S) (hσ : IsStrictColax σ) :
    StrictPosetTrans F G := ⟨σ.app, hσ⟩

@[simp]
lemma LaxSigmaTrans.toStrict_app_obj (l : LaxSigmaTrans F G S) (hl : IsStrictLax l)
    (A : C) (x : F.obj A) : ((l.toStrict hl).app A).obj x = (l.app A).obj x := by rfl
@[simp]
lemma ColaxSigmaTrans.toStrict_app_obj (σ : ColaxSigmaTrans F G S) (hσ : IsStrictColax σ)
    (A : C) (x : F.obj A) : ((σ.toStrict hσ).app A).obj x = (σ.app A).obj x := by rfl
@[simp]
lemma LaxSigmaTrans.toLax_toStrict (l : LaxSigmaTrans F G S) (hl : IsStrictLax l) :
    StrictPosetTrans.toLax S (l.toStrict hl) = l :=
  LaxSigmaTrans.ext fun _ _ ↦ by simp [LaxSigmaTrans.toStrict]
@[simp]
lemma ColaxSigmaTrans.toColax_toStrict (σ : ColaxSigmaTrans F G S) (hσ : IsStrictColax σ) :
    StrictPosetTrans.toColax S (σ.toStrict hσ) = σ :=
  ColaxSigmaTrans.ext fun _ _ ↦ by simp [ColaxSigmaTrans.toStrict]

lemma isStrictLax_iff_exists (l : LaxSigmaTrans F G S) :
    IsStrictLax l ↔ ∃ τ : StrictPosetTrans F G, StrictPosetTrans.toLax S τ = l :=
  ⟨fun hl ↦ ⟨l.toStrict hl, l.toLax_toStrict hl⟩,
   fun ⟨τ, hτ⟩ _ _ f x ↦ by rw [← hτ]; simpa using τ.strict f x⟩
lemma isStrictColax_iff_exists (σ : ColaxSigmaTrans F G S) :
    IsStrictColax σ ↔ ∃ τ : StrictPosetTrans F G, StrictPosetTrans.toColax S τ = σ :=
  ⟨fun hσ ↦ ⟨σ.toStrict hσ, σ.toColax_toStrict hσ⟩,
   fun ⟨τ, hτ⟩ _ _ f x ↦ by rw [← hτ]; simpa using τ.strict f x⟩

lemma isStrictLax_iff_colax (l : LaxSigmaTrans F G S) :
    IsStrictLax l ↔
      ∃ σ : ColaxSigmaTrans F G S, LaxSigmaTrans.forget l = ColaxSigmaTrans.forget σ := by
  refine ⟨fun hl ↦ ⟨StrictPosetTrans.toColax S (l.toStrict hl),
    SigmaTrans.ext fun _ _ ↦ by simp [LaxSigmaTrans.toStrict]⟩, ?_⟩
  rintro ⟨σ, h⟩ A B f x
  have heq : ∀ D y, (l.app D).obj y = (σ.app D).obj y := fun D y ↦ by
    simpa using congrArg (fun τ ↦ (τ.app D).obj y) h
  refine le_antisymm ?_ (l.lax f x)
  rw [heq A x, heq B ((F.map f).toFunctor.obj x)]; exact σ.colax f x

lemma isStrictColax_iff_lax (σ : ColaxSigmaTrans F G S) :
    IsStrictColax σ ↔
      ∃ l : LaxSigmaTrans F G S, LaxSigmaTrans.forget l = ColaxSigmaTrans.forget σ := by
  refine ⟨fun hσ ↦ ⟨StrictPosetTrans.toLax S (σ.toStrict hσ),
    SigmaTrans.ext fun _ _ ↦ by simp [ColaxSigmaTrans.toStrict]⟩, ?_⟩
  rintro ⟨l, h⟩ A B f x
  have heq : ∀ D y, (l.app D).obj y = (σ.app D).obj y := fun D y ↦ by
    simpa using congrArg (fun τ ↦ (τ.app D).obj y) h
  refine le_antisymm (σ.colax f x) ?_
  rw [← heq A x, ← heq B ((F.map f).toFunctor.obj x)]; exact l.lax f x

variable [HasCompleteFibers G]

/-- Four equivalent formulations of the strictness condition for `(F, G, S)`. -/
theorem strictness_tfae (hSup : PreservesSupOn G S) (hInf : PreservesNonemptyInfOn G S)
    (hTop : HasColaxTop F G S) :
    List.TFAE
      [ ∀ l : LaxSigmaTrans F G S, IsStrictColax (laxBar hInf hTop l),
        ∀ l : LaxSigmaTrans F G S, IsLaxMonadAlgebra hSup hInf hTop l ↔ IsStrictLax l,
        ∀ σ : ColaxSigmaTrans F G S, IsStrictLax (colaxUnder hSup σ),
        ∀ σ : ColaxSigmaTrans F G S,
          IsColaxComonadCoalgebra hSup hInf hTop σ ↔ IsStrictColax σ ] := by
  tfae_have 1 → 2 := fun h1 l ↦ ⟨fun hl ↦ by
      obtain ⟨τ, hτ⟩ := (isStrictColax_iff_exists _).mp (h1 l)
      exact (isStrictLax_iff_exists l).mpr ⟨τ, by rw [← colaxUnder_toColax hSup τ, hτ]; exact hl⟩,
    fun hl ↦ let ⟨τ, hτ⟩ := (isStrictLax_iff_exists l).mp hl; hτ ▸ laxMonad_toLax hSup hInf hTop τ⟩
  tfae_have 2 → 3 := fun h2 σ ↦
    (h2 (colaxUnder hSup σ)).mp (colaxUnder_laxBar_colaxUnder hSup hInf hTop σ)
  tfae_have 3 → 4 := fun h3 σ ↦ ⟨fun hσ ↦ by
      obtain ⟨τ, hτ⟩ := (isStrictLax_iff_exists _).mp (h3 σ)
      exact (isStrictColax_iff_exists σ).mpr
        ⟨τ, by rw [← laxBar_toLax hInf hTop τ, hτ]; exact hσ⟩,
    fun hσ ↦ let ⟨τ, hτ⟩ := (isStrictColax_iff_exists σ).mp hσ; hτ ▸ colaxComonad_toColax ..⟩
  tfae_have 4 → 1 := fun h4 l ↦
    (h4 (laxBar hInf hTop l)).mp (laxBar_colaxUnder_laxBar hSup hInf hTop l)
  tfae_finish

/-- Four equivalent formulations of the strictness condition under full meet preservation on `S`.
-/
theorem strictness_tfae_of_preservesInfOn (hSup : PreservesSupOn G S) (hInf : PreservesInfOn G S) :
    List.TFAE
      [ ∀ l : LaxSigmaTrans F G S, IsStrictColax (laxBar hInf.toNonempty hInf.hasColaxTop l),
        ∀ l : LaxSigmaTrans F G S,
          IsLaxMonadAlgebra hSup hInf.toNonempty hInf.hasColaxTop l ↔ IsStrictLax l,
        ∀ σ : ColaxSigmaTrans F G S, IsStrictLax (colaxUnder hSup σ),
        ∀ σ : ColaxSigmaTrans F G S,
          IsColaxComonadCoalgebra hSup hInf.toNonempty hInf.hasColaxTop σ ↔ IsStrictColax σ ] :=
  strictness_tfae hSup hInf.toNonempty hInf.hasColaxTop

/-- `(F, G, S)` satisfies the strictness condition if `laxBar hInf hTop l` is strict for all `l`.
-/
def SatisfiesStrictness (hInf : PreservesNonemptyInfOn G S) (hTop : HasColaxTop F G S) : Prop :=
  ∀ l : LaxSigmaTrans F G S, IsStrictColax (laxBar (F := F) (G := G) (S := S) hInf hTop l)

lemma satisfiesStrictness_iff (hInf : PreservesNonemptyInfOn G S) (hTop : HasColaxTop F G S) :
    SatisfiesStrictness (F := F) (G := G) (S := S) hInf hTop ↔
      ∀ l : LaxSigmaTrans F G S, IsStrictColax (laxBar hInf hTop l) :=
  Iff.rfl

section Strictification
variable (hInf : PreservesNonemptyInfOn G S) (hTop : HasColaxTop F G S)
variable (hs : SatisfiesStrictness (F := F) (G := G) (S := S) hInf hTop)

/-- Under strictness, `L = laxBar` factors through `[F, G]_s`, giving a left adjoint
`strictifyLax : [F, G]_l^S → [F, G]_s` to `StrictPosetTrans.toLax S`. -/
noncomputable def strictifyLax : LaxSigmaTrans F G S →o StrictPosetTrans F G where
  toFun l := (laxBar hInf hTop l).toStrict (hs l)
  monotone' _ _ h := (laxBar hInf hTop).monotone h

@[simp]
lemma toColax_strictifyLax (l : LaxSigmaTrans F G S) :
    StrictPosetTrans.toColax S (strictifyLax hInf hTop hs l) = laxBar hInf hTop l :=
  ColaxSigmaTrans.ext fun _ _ ↦ by simp [strictifyLax, ColaxSigmaTrans.toStrict]
@[simp]
lemma strictifyLax_toLax (τ : StrictPosetTrans F G) :
    strictifyLax hInf hTop hs (StrictPosetTrans.toLax S τ) = τ :=
  StrictPosetTrans.toColax_injective (by rw [toColax_strictifyLax, laxBar_toLax])

/-- `strictifyLax ⊣ StrictPosetTrans.toLax S`: left adjoint to `[F, G]_s ↪ [F, G]_l^S`. -/
theorem gc_strictifyLax_toLax :
    GaloisConnection (strictifyLax hInf hTop hs) (StrictPosetTrans.toLax S) := fun l τ ↦ by
  rw [← StrictPosetTrans.toColax_le_iff (S := S), toColax_strictifyLax, laxBar_apply,
    gc_leftAdjointColax_forget, ← forget_toLax_eq_forget_toColax, LaxSigmaTrans.forget_le_iff]

variable (hSup : PreservesSupOn G S)

/-- Under strictness, `R = colaxUnder` factors through `[F, G]_s`, giving a right adjoint
`strictifyColax : [F, G]_c^S → [F, G]_s` to `StrictPosetTrans.toColax S`. -/
noncomputable def strictifyColax : ColaxSigmaTrans F G S →o StrictPosetTrans F G where
  toFun σ :=
    have h3 : ∀ σ' : ColaxSigmaTrans F G S, IsStrictLax (colaxUnder hSup σ') :=
      ((strictness_tfae hSup hInf hTop).out 1 3).mp hs
    (colaxUnder hSup σ).toStrict (h3 σ)
  monotone' _ _ h := (colaxUnder hSup).monotone h

@[simp]
lemma toLax_strictifyColax (σ : ColaxSigmaTrans F G S) :
    StrictPosetTrans.toLax S (strictifyColax hInf hTop hs hSup σ) = colaxUnder hSup σ :=
  LaxSigmaTrans.ext fun _ _ ↦ by simp [strictifyColax, LaxSigmaTrans.toStrict]
@[simp]
lemma strictifyColax_toColax (τ : StrictPosetTrans F G) :
    strictifyColax hInf hTop hs hSup (StrictPosetTrans.toColax S τ) = τ :=
  StrictPosetTrans.toLax_injective (by rw [toLax_strictifyColax, colaxUnder_toColax])

/-- `StrictPosetTrans.toColax S ⊣ strictifyColax`: right adjoint to `[F, G]_s ↪ [F, G]_c^S`. -/
theorem gc_toColax_strictifyColax :
    GaloisConnection (StrictPosetTrans.toColax S) (strictifyColax hInf hTop hs hSup) :=
  fun τ σ ↦ by
    rw [← ColaxSigmaTrans.forget_le_iff, ← forget_toLax_eq_forget_toColax,
      gc_forget_rightAdjointLax hSup, ← colaxUnder_apply,
      ← toLax_strictifyColax hInf hTop hs hSup, StrictPosetTrans.toLax_le_iff]

end Strictification
end Strictness

section StrictCompleteness

variable {C : Type u} [Bicategory.{w, v} C] [Bicategory.Strict C]
variable {F : StrictPseudofunctor C Cat.{v₁, u₁}}
variable {G : StrictPosetFunctor.{w, v, u, u₂} C} [HasCompleteFibers G] {S : MorphismSet C}

/-- Pointwise join `λ_A(x) = ⨆ i, τ_i A x` of strict transformations as a lax transformation. -/
noncomputable def pointwiseSupLax (hSup : PreservesSupOn G S) {ι : Sort*}
    (τ : ι → StrictPosetTrans F G) : LaxSigmaTrans F G S :=
  laxSup hSup (Set.range fun i ↦ StrictPosetTrans.toLax S (τ i))

lemma isLUB_pointwiseSupLax_app_obj (hSup : PreservesSupOn G S) {ι : Sort*}
    (τ : ι → StrictPosetTrans F G) (A : C) (x : F.obj A) :
    IsLUB (Set.range fun i ↦ ((τ i).app A).obj x) (((pointwiseSupLax hSup τ).app A).obj x) := by
  have h := isLUB_laxSup_app_obj hSup (Set.range fun i ↦ StrictPosetTrans.toLax S (τ i)) A x
  rw [← Set.range_comp] at h; simpa [Function.comp_def, pointwiseSupLax] using h

lemma pointwiseSupLax_app_obj_eq_iSup (hSup : PreservesSupOn G S) {ι : Sort*}
    (τ : ι → StrictPosetTrans F G) (A : C) [SupSet (G.obj A)]
    (hLUB : ∀ s : Set (G.obj A), IsLUB s (sSup s)) (x : F.obj A) :
    ((pointwiseSupLax hSup τ).app A).obj x = ⨆ i, ((τ i).app A).obj x :=
  (isLUB_pointwiseSupLax_app_obj hSup τ A x).unique (hLUB _)

/-- Pointwise meet of strict transformations as a colax transformation (equal to the colax top on
an empty index). -/
noncomputable def pointwiseInfColax (hInf : PreservesNonemptyInfOn G S) (hTop : HasColaxTop F G S)
    {ι : Sort*} (τ : ι → StrictPosetTrans F G) : ColaxSigmaTrans F G S :=
  colaxInf hInf hTop (Set.range fun i ↦ StrictPosetTrans.toColax S (τ i))

lemma isGLB_pointwiseInfColax_app_obj (hInf : PreservesNonemptyInfOn G S) (hTop : HasColaxTop F G S)
    {ι : Sort*} [Nonempty ι] (τ : ι → StrictPosetTrans F G) (A : C) (x : F.obj A) :
    IsGLB (Set.range fun i ↦ ((τ i).app A).obj x)
      (((pointwiseInfColax hInf hTop τ).app A).obj x) := by
  have hne : (Set.range fun i ↦ StrictPosetTrans.toColax S (τ i)).Nonempty :=
    let ⟨i⟩ := ‹Nonempty ι›; ⟨_, i, rfl⟩
  have h := isGLB_colaxInf_app_obj hInf hTop
    (Set.range fun i ↦ StrictPosetTrans.toColax S (τ i)) hne A x
  rw [← Set.range_comp] at h; simpa [Function.comp_def, pointwiseInfColax] using h

lemma pointwiseInfColax_app_obj_eq_iInf (hInf : PreservesNonemptyInfOn G S)
    (hTop : HasColaxTop F G S) {ι : Sort*} [Nonempty ι] (τ : ι → StrictPosetTrans F G) (A : C)
    [InfSet (G.obj A)] (hGLB : ∀ s : Set (G.obj A), IsGLB s (sInf s)) (x : F.obj A) :
    ((pointwiseInfColax hInf hTop τ).app A).obj x = ⨅ i, ((τ i).app A).obj x :=
  (isGLB_pointwiseInfColax_app_obj hInf hTop τ A x).unique (hGLB _)

lemma isGLB_pointwiseInfColax_app_obj_of_preservesInfOn (hInf : PreservesInfOn G S) {ι : Sort*}
    (τ : ι → StrictPosetTrans F G) (A : C) (x : F.obj A) :
    IsGLB (Set.range fun i ↦ ((τ i).app A).obj x)
      (((pointwiseInfColax hInf.toNonempty hInf.hasColaxTop τ).app A).obj x) := by
  have h := isGLB_colaxInf_app_obj_of_preservesInfOn hInf
    (Set.range fun i ↦ StrictPosetTrans.toColax S (τ i)) A x
  rw [← Set.range_comp] at h; simpa [Function.comp_def, pointwiseInfColax] using h

lemma pointwiseInfColax_app_obj_eq_iInf_of_preservesInfOn (hInf : PreservesInfOn G S) {ι : Sort*}
    (τ : ι → StrictPosetTrans F G) (A : C) [InfSet (G.obj A)]
    (hGLB : ∀ s : Set (G.obj A), IsGLB s (sInf s)) (x : F.obj A) :
    ((pointwiseInfColax hInf.toNonempty hInf.hasColaxTop τ).app A).obj x =
      ⨅ i, ((τ i).app A).obj x :=
  (isGLB_pointwiseInfColax_app_obj_of_preservesInfOn hInf τ A x).unique (hGLB _)

variable (hSup : PreservesSupOn G S) (hInf : PreservesNonemptyInfOn G S) (hTop : HasColaxTop F G S)
variable (hs : SatisfiesStrictness (F := F) (G := G) (S := S) hInf hTop)

/-- Join in `[F, G]_s` under strictness: strictify the pointwise join in `[F, G]_l^S`. -/
noncomputable def strictSup (T : Set (StrictPosetTrans F G)) : StrictPosetTrans F G :=
  strictifyLax hInf hTop hs (laxSup hSup (StrictPosetTrans.toLax S '' T))

lemma strictSup_apply (T : Set (StrictPosetTrans F G)) :
    strictSup hSup hInf hTop hs T =
      strictifyLax hInf hTop hs (laxSup hSup (StrictPosetTrans.toLax S '' T)) := by rfl

theorem isLUB_strictSup (T : Set (StrictPosetTrans F G)) :
    IsLUB T (strictSup hSup hInf hTop hs T) := by
  refine ⟨fun τ hτ ↦ ?_, fun u hu ↦ ?_⟩
  · have hmon := (strictifyLax hInf hTop hs).monotone
      ((isLUB_laxSup hSup (StrictPosetTrans.toLax S '' T)).1 ⟨τ, hτ, rfl⟩)
    rwa [strictifyLax_toLax] at hmon
  · refine (gc_strictifyLax_toLax hInf hTop hs _ u).mpr ((isLUB_laxSup hSup _).2 ?_)
    rintro _ ⟨τ, hτ, rfl⟩; exact StrictPosetTrans.toLax_le_iff.mpr (hu hτ)

/-- Complete lattice on `[F, G]_s` under join/nonempty-meet preservation, colax top, and
strictness. -/
@[instance_reducible]
noncomputable def completeLatticeStrict : CompleteLattice (StrictPosetTrans F G) :=
  let : SupSet (StrictPosetTrans F G) := ⟨strictSup hSup hInf hTop hs⟩
  completeLatticeOfSup (StrictPosetTrans F G) (isLUB_strictSup hSup hInf hTop hs)

/-- Complete lattice on `[F, G]_s` under full join/meet preservation on `S` and strictness. -/
@[instance_reducible]
noncomputable def completeLatticeStrict_of_preservesInfOn (hSup' : PreservesSupOn G S)
    (hInf' : PreservesInfOn G S)
    (hs' : SatisfiesStrictness (F := F) (G := G) (S := S) hInf'.toNonempty hInf'.hasColaxTop) :
    CompleteLattice (StrictPosetTrans F G) :=
  completeLatticeStrict hSup' hInf'.toNonempty hInf'.hasColaxTop hs'

/-- Join formula in `[F, G]_s`: under strictness, the join of `(τ i)` in `[F, G]_s` is
`strictifyLax hInf hTop hs (pointwiseSupLax hSup τ)`. -/
theorem isLUB_strictifyLax_iSup {ι : Sort*} (τ : ι → StrictPosetTrans F G) :
    IsLUB (Set.range τ) (strictifyLax hInf hTop hs (pointwiseSupLax hSup τ)) := by
  have h := isLUB_strictSup hSup hInf hTop hs (Set.range τ)
  rwa [strictSup, ← Set.range_comp] at h

/-- Dual meet formula in `[F, G]_s`: under strictness, the meet of `(τ i)` in `[F, G]_s` is
`strictifyColax hInf hTop hs hSup (pointwiseInfColax hInf hTop τ)`. -/
theorem isGLB_strictifyColax_iInf {ι : Sort*} (τ : ι → StrictPosetTrans F G) :
    IsGLB (Set.range τ)
      (strictifyColax hInf hTop hs hSup (pointwiseInfColax hInf hTop τ)) := by
  refine ⟨?_, fun u hu ↦ ?_⟩
  · rintro _ ⟨i, rfl⟩
    have hle : pointwiseInfColax hInf hTop τ ≤ StrictPosetTrans.toColax S (τ i) :=
      (isGLB_colaxInf hInf hTop (Set.range fun j ↦ StrictPosetTrans.toColax S (τ j))).1 ⟨i, rfl⟩
    have hmon := (strictifyColax hInf hTop hs hSup).monotone hle
    rwa [strictifyColax_toColax] at hmon
  · refine (gc_toColax_strictifyColax hInf hTop hs hSup u _).mp
      ((isGLB_colaxInf hInf hTop _).2 ?_)
    rintro _ ⟨i, rfl⟩; exact StrictPosetTrans.toColax_le_iff.mpr (hu ⟨i, rfl⟩)

end StrictCompleteness

end Papers.arxiv_2210_01720
