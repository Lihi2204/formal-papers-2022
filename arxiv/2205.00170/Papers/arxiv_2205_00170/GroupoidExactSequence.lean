module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florio M. Ciaglia, Fabio Di Cosmo, Alberto
   Ibort, Giuseppe Marmo, "Quantum Tomography and Schwinger's Picture of Quantum Mechanics",
   arXiv:2205.00170 (v1), https://arxiv.org/abs/2205.00170, DOI:
   https://doi.org/10.1088/1751-8121/ac7591. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.Adjunction.Codiscrete
public import PaperLib.CategoryTheory.Groupoid.Basic
public import PaperLib.CategoryTheory.Groupoid.NormalSubgroupoid

/-!
# Connected Groupoid Exact Sequence and Gauge Splitting

Formalization of the connected groupoid exact sequence and gauge splitting in Schwinger's picture
of quantum mechanics (Section 4.2 of Ciaglia, Di Cosmo, Ibort, and Marmo, *Quantum Tomography and
Schwinger's Picture of Quantum Mechanics*, `arXiv:2205.00170v1`), under standard Lean axioms:

For any groupoid `G`, we construct `anchorFunctor G : G ⥤ Codiscrete G` and
`isotropySubgroupoid G := Subgroupoid.ker (anchorFunctor G)`, prove that `isotropySubgroupoid G`
is wide, normal, and totally disconnected, establish exactness of `1_Ω → G₀ → G → G(Ω) → 1`,
and construct the explicit equivalence `SingleObj (End x₀) × Codiscrete G ≌ G` (with strict
inverse functors `splitIsoFunctor` and `splitIsoInv` splitting `anchorFunctor G`) together
with its existence for `[IsConnected G]`.

## Main declarations

* `Papers.«arxiv-2205.00170».anchorFunctor`,
  `Papers.«arxiv-2205.00170».anchorFunctor_obj_bijective`,
  `Papers.«arxiv-2205.00170».isotropySubgroupoid`,
  `Papers.«arxiv-2205.00170».isotropySubgroupoid_isWide`,
  `Papers.«arxiv-2205.00170».isotropySubgroupoid_isNormal`,
  `Papers.«arxiv-2205.00170».isotropySubgroupoid_isTotallyDisconnected`,
  `Papers.«arxiv-2205.00170».isotropyHom_obj_bijective`,
  `Papers.«arxiv-2205.00170».im_isotropyHom_eq_ker_anchorFunctor`,
  `Papers.«arxiv-2205.00170».im_anchorFunctor_eq_top_of_isPreconnected`,
  `Papers.«arxiv-2205.00170».isotropyVertexMulEquiv_of_isPreconnected`,
  `Papers.«arxiv-2205.00170».splitIsoFunctor`,
  `Papers.«arxiv-2205.00170».splitIsoInv`,
  `Papers.«arxiv-2205.00170».splitIsoFunctor_comp_splitIsoInv`,
  `Papers.«arxiv-2205.00170».splitIsoInv_comp_splitIsoFunctor`,
  `Papers.«arxiv-2205.00170».splitIsoFunctor_obj_bijective`,
  `Papers.«arxiv-2205.00170».splitIsoInv_obj_bijective`,
  `Papers.«arxiv-2205.00170».splitIsoFunctor_map_bijective`,
  `Papers.«arxiv-2205.00170».splitIsoInv_map_bijective`,
  `Papers.«arxiv-2205.00170».splitEquivalence`,
  `Papers.«arxiv-2205.00170».splitIsoInv_comp_snd`,
  `Papers.«arxiv-2205.00170».splitIsoFunctor_map_at_basepoint`,
  `Papers.«arxiv-2205.00170».splitIsoInv_map_at_basepoint`,
  `Papers.«arxiv-2205.00170».exists_connected_groupoid_splitting`.

## Source correspondence

* Source: `Tomography_koopman_revision_submitted.tex`,
  Section 4.2 (*Groupoid approach to Quantum Mechanics*, lines 373–435).

-/

public section

open CategoryTheory

namespace Papers.arxiv_2205_00170

/-! ### 1. Connected Groupoid Exact Sequence and Splitting -/

section GroupoidExactSequence

universe v u

/-- Anchor functor `(t × s) : G ⥤ Codiscrete G` sending each object `x` to `Codiscrete.mk x` and
every morphism to the unique morphism in the pair groupoid `Codiscrete G`. -/
def anchorFunctor (G : Type u) [Category.{v} G] : G ⥤ Codiscrete G where
  obj := Codiscrete.mk
  map _ := default

theorem anchorFunctor_def (G : Type u) [Category.{v} G] :
    anchorFunctor G = { obj := Codiscrete.mk, map := fun _ ↦ default } := by rfl

@[simp, grind =] theorem anchorFunctor_obj (G : Type u) [Category.{v} G] (x : G) :
    (anchorFunctor G).obj x = Codiscrete.mk x := by rfl

@[simp, grind =] theorem anchorFunctor_map (G : Type u) [Category.{v} G] {x y : G} (f : x ⟶ y) :
    (anchorFunctor G).map f = default := by rfl

/-- `anchorFunctor G` is bijective on objects. -/
theorem anchorFunctor_obj_bijective (G : Type u) [Category.{v} G] :
    Function.Bijective (anchorFunctor G).obj :=
  codiscreteEquiv.symm.bijective

/-- Isotropy subgroupoid `G₀ = ker (anchorFunctor G)` consisting of all vertex loops `x ⟶ x`. -/
def isotropySubgroupoid (G : Type u) [Groupoid.{v} G] : Subgroupoid G :=
  Subgroupoid.ker (anchorFunctor G)

theorem isotropySubgroupoid_def (G : Type u) [Groupoid.{v} G] :
    isotropySubgroupoid G = Subgroupoid.ker (anchorFunctor G) := by rfl

/-- An arrow `f : x ⟶ y` belongs to `isotropySubgroupoid G` if and only if `x = y`. -/
@[simp, grind =]
theorem mem_isotropySubgroupoid_arrows_iff {G : Type u} [Groupoid.{v} G] {x y : G} (f : x ⟶ y) :
    f ∈ (isotropySubgroupoid G).arrows x y ↔ x = y := by
  rw [isotropySubgroupoid_def, Subgroupoid.mem_ker_iff]
  refine ⟨fun ⟨h, _⟩ ↦ congrArg Codiscrete.as h, fun h ↦ ?_⟩
  subst h; exact ⟨rfl, Subsingleton.elim _ _⟩

/-- Every object of `G` belongs to `(isotropySubgroupoid G).objs`. -/
theorem mem_isotropySubgroupoid_objs {G : Type u} [Groupoid.{v} G] (x : G) :
    x ∈ (isotropySubgroupoid G).objs :=
  ⟨𝟙 x, (mem_isotropySubgroupoid_arrows_iff (𝟙 x)).mpr rfl⟩

/-- The object set of `isotropySubgroupoid G` is `Set.univ`. -/
@[simp] theorem isotropySubgroupoid_objs_eq_univ (G : Type u) [Groupoid.{v} G] :
    (isotropySubgroupoid G).objs = Set.univ :=
  Set.eq_univ_iff_forall.mpr mem_isotropySubgroupoid_objs

/-- `isotropySubgroupoid G` is wide (`Subgroupoid.IsWide`). -/
theorem isotropySubgroupoid_isWide (G : Type u) [Groupoid.{v} G] :
    (isotropySubgroupoid G).IsWide :=
  ⟨fun x ↦ (mem_isotropySubgroupoid_arrows_iff (𝟙 x)).mpr rfl⟩

/-- `isotropySubgroupoid G` is normal (`Subgroupoid.IsNormal`). -/
theorem isotropySubgroupoid_isNormal (G : Type u) [Groupoid.{v} G] :
    (isotropySubgroupoid G).IsNormal :=
  Subgroupoid.ker_isNormal (anchorFunctor G)

/-- `isotropySubgroupoid G` is totally disconnected (`Subgroupoid.IsTotallyDisconnected`). -/
theorem isotropySubgroupoid_isTotallyDisconnected (G : Type u) [Groupoid.{v} G] :
    (isotropySubgroupoid G).IsTotallyDisconnected :=
  (Subgroupoid.isTotallyDisconnected_iff _).mpr fun _ _ ⟨f, hf⟩ ↦
    (mem_isotropySubgroupoid_arrows_iff f).mp hf

/-- Canonical inclusion `(isotropySubgroupoid G).objs ⥤ G` is faithful. -/
instance instFaithfulIsotropyHom (G : Type u) [Groupoid.{v} G] :
    (Subgroupoid.hom (isotropySubgroupoid G)).Faithful where
  map_injective h := Subgroupoid.hom.faithful (isotropySubgroupoid G) _ _ h

/-- Canonical inclusion `(isotropySubgroupoid G).objs ⥤ G` is bijective on objects. -/
theorem isotropyHom_obj_bijective (G : Type u) [Groupoid.{v} G] :
    Function.Bijective (Subgroupoid.hom (isotropySubgroupoid G)).obj :=
  ⟨Subgroupoid.hom.inj_on_objects (isotropySubgroupoid G),
    fun x ↦ ⟨⟨x, mem_isotropySubgroupoid_objs x⟩, rfl⟩⟩

/-- Exactness at the middle term `G`: the image of `isotropySubgroupoid G` equals the kernel of
`anchorFunctor G`. -/
theorem im_isotropyHom_eq_ker_anchorFunctor (G : Type u) [Groupoid.{v} G] :
    Subgroupoid.im (Subgroupoid.hom (isotropySubgroupoid G))
      (Subgroupoid.hom.inj_on_objects (isotropySubgroupoid G)) =
      Subgroupoid.ker (anchorFunctor G) := by
  ext x y f
  rw [Subgroupoid.mem_im_iff, ← isotropySubgroupoid_def, mem_isotropySubgroupoid_arrows_iff]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨⟨a, _⟩, ⟨b, _⟩, g, rfl, rfl, _⟩
    exact (mem_isotropySubgroupoid_arrows_iff g.1).mp g.2
  · subst h
    refine ⟨⟨x, mem_isotropySubgroupoid_objs x⟩, ⟨x, mem_isotropySubgroupoid_objs x⟩,
      ⟨f, (mem_isotropySubgroupoid_arrows_iff f).mpr rfl⟩, rfl, rfl, ?_⟩
    change f = eqToHom rfl ≫ f ≫ eqToHom rfl
    rw [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- When `G` is preconnected, `anchorFunctor G : G ⥤ Codiscrete G` is full on every hom-set. -/
instance instFullAnchorFunctorOfIsPreconnected (G : Type u) [Groupoid.{v} G] [IsPreconnected G] :
    (anchorFunctor G).Full where
  map_surjective {x y} u := by
    obtain ⟨f⟩ := (Groupoid.isPreconnected_iff_forall_nonempty_hom G).mp inferInstance x y
    exact ⟨f, Subsingleton.elim _ u⟩

/-- When `G` is preconnected, the image of `anchorFunctor G` is the entire pair groupoid `⊤`. -/
theorem im_anchorFunctor_eq_top_of_isPreconnected (G : Type u) [Groupoid.{v} G]
    [IsPreconnected G] :
    Subgroupoid.im (anchorFunctor G) (anchorFunctor_obj_bijective G).1 = ⊤ := by
  ext x y u
  obtain ⟨x', rfl⟩ := (anchorFunctor_obj_bijective G).2 x
  obtain ⟨y', rfl⟩ := (anchorFunctor_obj_bijective G).2 y
  obtain ⟨f, rfl⟩ := (anchorFunctor G).map_surjective u
  rw [Subgroupoid.mem_im_iff]
  exact ⟨fun _ ↦ Subgroupoid.mem_top _,
    fun _ ↦ ⟨x', y', f, rfl, rfl, Subsingleton.elim _ _⟩⟩

/-- In a preconnected groupoid `G`, all vertex isotropy groups `End x` are isomorphic to the
vertex group `End x₀` at any chosen basepoint `x₀ : G`. -/
theorem isotropyVertexMulEquiv_of_isPreconnected (G : Type u) [Groupoid.{v} G] [IsPreconnected G]
    (x₀ x : G) : Nonempty (End x₀ ≃* End x) := by
  obtain ⟨f⟩ := (Groupoid.isPreconnected_iff_forall_nonempty_hom G).mp inferInstance x₀ x
  exact ⟨Groupoid.endConjOfHom f⟩

section GaugeSplitting

variable {G : Type u} [Groupoid.{v} G] (x₀ : G) (α : ∀ x : G, (x₀ ⟶ x))

/-- Forward splitting functor `SingleObj (End x₀) × Codiscrete G ⥤ G` determined by a basepoint
`x₀ : G` and a section `α : ∀ x : G, (x₀ ⟶ x)`, sending `(★, y) ↦ y.as` and
`(γ, _) ↦ (α y₁)⁻¹ ≫ γ ≫ α y₂`. -/
@[expose] def splitIsoFunctor : SingleObj (End x₀) × Codiscrete G ⥤ G where
  obj p := p.2.as
  map {p₁ p₂} φ := Groupoid.inv (α p₁.2.as) ≫ φ.1.asHom ≫ α p₂.2.as
  map_id p := by change Groupoid.inv (α p.2.as) ≫ 𝟙 x₀ ≫ α p.2.as = 𝟙 p.2.as; simp
  map_comp {p₁ p₂ p₃} φ ψ := by
    change Groupoid.inv (α p₁.2.as) ≫ (φ.1.asHom ≫ ψ.1.asHom) ≫ α p₃.2.as = _
    simp [Category.assoc]

/-- Inverse splitting functor `G ⥤ SingleObj (End x₀) × Codiscrete G` determined by `x₀` and
`α`, sending `x ↦ (★, Codiscrete.mk x)` and `f : x ⟶ y` to `(α x ≫ f ≫ (α y)⁻¹, default)`. -/
@[expose] def splitIsoInv : G ⥤ SingleObj (End x₀) × Codiscrete G where
  obj x := (SingleObj.star (End x₀), Codiscrete.mk x)
  map {x y} f := (End.of (α x ≫ f ≫ Groupoid.inv (α y)), default)
  map_id x := by
    ext
    · change End.of (α x ≫ 𝟙 x ≫ Groupoid.inv (α x)) = End.of (𝟙 x₀); simp
    · rfl
  map_comp {x y z} f g := by
    ext
    · change End.of (α x ≫ (f ≫ g) ≫ Groupoid.inv (α z)) =
        End.of ((α x ≫ f ≫ Groupoid.inv (α y)) ≫ (α y ≫ g ≫ Groupoid.inv (α z)))
      simp [Category.assoc]
    · rfl

theorem splitIsoFunctor_def :
    splitIsoFunctor x₀ α =
      { obj := fun p ↦ p.2.as
        map := fun {p₁ p₂} φ ↦ Groupoid.inv (α p₁.2.as) ≫ φ.1.asHom ≫ α p₂.2.as
        map_id := (splitIsoFunctor x₀ α).map_id
        map_comp := (splitIsoFunctor x₀ α).map_comp } := by rfl

@[simp, grind =] theorem splitIsoFunctor_obj (p : SingleObj (End x₀) × Codiscrete G) :
    (splitIsoFunctor x₀ α).obj p = p.2.as := by rfl

@[simp, grind =] theorem splitIsoFunctor_map {p₁ p₂ : SingleObj (End x₀) × Codiscrete G}
    (φ : p₁ ⟶ p₂) :
    (splitIsoFunctor x₀ α).map φ = Groupoid.inv (α p₁.2.as) ≫ φ.1.asHom ≫ α p₂.2.as := by rfl

theorem splitIsoInv_def :
    splitIsoInv x₀ α =
      { obj := fun x ↦ (SingleObj.star (End x₀), Codiscrete.mk x)
        map := fun {x y} f ↦ (End.of (α x ≫ f ≫ Groupoid.inv (α y)), default)
        map_id := (splitIsoInv x₀ α).map_id
        map_comp := (splitIsoInv x₀ α).map_comp } := by rfl

@[simp, grind =] theorem splitIsoInv_obj (x : G) :
    (splitIsoInv x₀ α).obj x = (SingleObj.star (End x₀), Codiscrete.mk x) := by rfl

@[simp, grind =] theorem splitIsoInv_map {x y : G} (f : x ⟶ y) :
    (splitIsoInv x₀ α).map f = (End.of (α x ≫ f ≫ Groupoid.inv (α y)), default) := by rfl

/-- `splitIsoFunctor x₀ α ⋙ splitIsoInv x₀ α` is strictly equal to the identity functor. -/
@[simp]
theorem splitIsoFunctor_comp_splitIsoInv :
    splitIsoFunctor x₀ α ⋙ splitIsoInv x₀ α = 𝟭 (SingleObj (End x₀) × Codiscrete G) := by
  refine CategoryTheory.Functor.hext (fun ⟨⟨⟩, ⟨_⟩⟩ ↦ rfl) fun ⟨⟨⟩, ⟨x₁⟩⟩ ⟨⟨⟩, ⟨x₂⟩⟩ φ ↦ ?_
  rcases φ with ⟨⟨γ⟩, u⟩
  have hu : u = default := Subsingleton.elim _ _
  subst hu
  refine heq_of_eq (Prod.ext ?_ rfl)
  change End.of (α x₁ ≫ (Groupoid.inv (α x₁) ≫ γ ≫ α x₂) ≫ Groupoid.inv (α x₂)) = End.of γ
  simp [Category.assoc]

/-- `splitIsoInv x₀ α ⋙ splitIsoFunctor x₀ α` is strictly equal to `𝟭 G`. -/
@[simp]
theorem splitIsoInv_comp_splitIsoFunctor :
    splitIsoInv x₀ α ⋙ splitIsoFunctor x₀ α = 𝟭 G := by
  refine CategoryTheory.Functor.hext (fun _ ↦ rfl) fun x y f ↦ heq_of_eq ?_
  change Groupoid.inv (α x) ≫ (α x ≫ f ≫ Groupoid.inv (α y)) ≫ α y = f
  simp [Category.assoc]

/-- `splitIsoFunctor x₀ α` is bijective on objects. -/
theorem splitIsoFunctor_obj_bijective :
    Function.Bijective (splitIsoFunctor x₀ α).obj :=
  ⟨fun ⟨⟨⟩, ⟨x₁⟩⟩ ⟨⟨⟩, ⟨x₂⟩⟩ h ↦ by cases h; rfl,
   fun x ↦ ⟨(SingleObj.star (End x₀), Codiscrete.mk x), rfl⟩⟩

/-- `splitIsoInv x₀ α` is bijective on objects. -/
theorem splitIsoInv_obj_bijective :
    Function.Bijective (splitIsoInv x₀ α).obj :=
  ⟨fun _ _ h ↦ congrArg (fun p ↦ p.2.as) h, fun ⟨⟨⟩, ⟨x⟩⟩ ↦ ⟨x, rfl⟩⟩

/-- `splitIsoFunctor x₀ α` is bijective on every hom-set. -/
theorem splitIsoFunctor_map_bijective (p₁ p₂ : SingleObj (End x₀) × Codiscrete G) :
    Function.Bijective (fun φ : p₁ ⟶ p₂ ↦ (splitIsoFunctor x₀ α).map φ) := by
  rcases p₁ with ⟨⟨⟩, ⟨x₁⟩⟩; rcases p₂ with ⟨⟨⟩, ⟨x₂⟩⟩
  refine ⟨fun φ ψ h ↦ ?_, fun f ↦ ?_⟩
  · have h' := congrArg (fun k : x₁ ⟶ x₂ ↦ (splitIsoInv x₀ α).map k) h
    have hfst : ((splitIsoInv x₀ α).map ((splitIsoFunctor x₀ α).map φ)).1 =
        ((splitIsoInv x₀ α).map ((splitIsoFunctor x₀ α).map ψ)).1 := congrArg Prod.fst h'
    have hred : ∀ γ : x₀ ⟶ x₀,
        End.of (α x₁ ≫ (Groupoid.inv (α x₁) ≫ γ ≫ α x₂) ≫ Groupoid.inv (α x₂)) =
          End.of γ := fun γ ↦ by
      congr 1; simp [Category.assoc]
    change End.of (α x₁ ≫ (Groupoid.inv (α x₁) ≫ φ.1.asHom ≫ α x₂) ≫ Groupoid.inv (α x₂)) =
      End.of (α x₁ ≫ (Groupoid.inv (α x₁) ≫ ψ.1.asHom ≫ α x₂) ≫ Groupoid.inv (α x₂)) at hfst
    rw [hred φ.1.asHom, hred ψ.1.asHom] at hfst
    exact Prod.ext hfst rfl
  · dsimp only [splitIsoFunctor] at f
    refine ⟨(End.of (α x₁ ≫ f ≫ Groupoid.inv (α x₂)), default), ?_⟩
    change Groupoid.inv (α x₁) ≫ (α x₁ ≫ f ≫ Groupoid.inv (α x₂)) ≫ α x₂ = f
    rw [← Category.assoc, ← Category.assoc, Groupoid.inv_comp, Category.id_comp,
      Category.assoc, Groupoid.inv_comp, Category.comp_id]

/-- `splitIsoInv x₀ α` is bijective on every hom-set. -/
theorem splitIsoInv_map_bijective (x y : G) :
    Function.Bijective (fun f : x ⟶ y ↦ (splitIsoInv x₀ α).map f) := by
  refine ⟨fun f g h ↦ ?_, fun φ ↦ ?_⟩
  · have h' := congrArg (splitIsoFunctor x₀ α).map h
    dsimp only [splitIsoFunctor, splitIsoInv] at h'
    simpa [Category.assoc] using h'
  · rcases φ with ⟨⟨γ⟩, u⟩
    have hu : u = default := Subsingleton.elim _ _; subst hu
    refine ⟨Groupoid.inv (α x) ≫ γ ≫ α y, Prod.ext ?_ rfl⟩
    change End.of (α x ≫ (Groupoid.inv (α x) ≫ γ ≫ α y) ≫ Groupoid.inv (α y)) = End.of γ
    simp [Category.assoc]

/-- Explicit equivalence of groupoids `SingleObj (End x₀) × Codiscrete G ≌ G` induced by a
basepoint `x₀ : G` and a gauge section `α : ∀ x : G, (x₀ ⟶ x)`. -/
def splitEquivalence : SingleObj (End x₀) × Codiscrete G ≌ G :=
  CategoryTheory.Equivalence.mk (splitIsoFunctor x₀ α) (splitIsoInv x₀ α)
    (eqToIso (splitIsoFunctor_comp_splitIsoInv x₀ α).symm)
    (eqToIso (splitIsoInv_comp_splitIsoFunctor x₀ α))

@[simp, grind =] theorem splitEquivalence_functor :
    (splitEquivalence x₀ α).functor = splitIsoFunctor x₀ α := by rfl

@[simp, grind =] theorem splitEquivalence_inverse :
    (splitEquivalence x₀ α).inverse = splitIsoInv x₀ α := by rfl

/-- `splitIsoInv x₀ α` splits the projection `anchorFunctor G : G ⥤ Codiscrete G`. -/
theorem splitIsoInv_comp_snd :
    splitIsoInv x₀ α ⋙ CategoryTheory.Prod.snd (SingleObj (End x₀)) (Codiscrete G) =
      anchorFunctor G := by rfl

/-- When `α x₀ = 𝟙 x₀`, `splitIsoFunctor x₀ α` restricts on the basepoint fiber to `End x₀`. -/
theorem splitIsoFunctor_map_at_basepoint (hα : α x₀ = 𝟙 x₀)
    (γ : (SingleObj.star (End x₀) : SingleObj (End x₀)) ⟶ SingleObj.star (End x₀)) :
    (splitIsoFunctor x₀ α).map
        (X := (SingleObj.star (End x₀), Codiscrete.mk x₀))
        (Y := (SingleObj.star (End x₀), Codiscrete.mk x₀))
        (γ, 𝟙 (Codiscrete.mk x₀)) =
      γ.asHom := by
  simp [hα]; rfl

/-- When `α x₀ = 𝟙 x₀`, `splitIsoInv x₀ α` sends any loop `γ : x₀ ⟶ x₀` to
`(End.of γ, 𝟙 (Codiscrete.mk x₀))`. -/
theorem splitIsoInv_map_at_basepoint (hα : α x₀ = 𝟙 x₀) (γ : x₀ ⟶ x₀) :
    (splitIsoInv x₀ α).map γ = (End.of γ, 𝟙 (Codiscrete.mk x₀)) := by
  ext
  · change End.of (α x₀ ≫ γ ≫ Groupoid.inv (α x₀)) = End.of γ; simp [hα]
  · rfl

end GaugeSplitting

/-- Every connected groupoid `G` admits a basepoint `x₀ : G` and a normalized gauge section
`α : ∀ x : G, (x₀ ⟶ x)` with `α x₀ = 𝟙 x₀` yielding a strict groupoid isomorphism
`SingleObj (End x₀) × Codiscrete G ≃ G` splitting `anchorFunctor G`. -/
theorem exists_connected_groupoid_splitting (G : Type u) [Groupoid.{v} G] [IsConnected G] :
    ∃ (x₀ : G) (α : ∀ x : G, (x₀ ⟶ x)),
      α x₀ = 𝟙 x₀ ∧
      splitIsoFunctor x₀ α ⋙ splitIsoInv x₀ α = 𝟭 (SingleObj (End x₀) × Codiscrete G) ∧
      splitIsoInv x₀ α ⋙ splitIsoFunctor x₀ α = 𝟭 G ∧
      splitIsoInv x₀ α ⋙ CategoryTheory.Prod.snd (SingleObj (End x₀)) (Codiscrete G) =
        anchorFunctor G := by
  classical
  obtain ⟨x₀⟩ := (inferInstance : Nonempty G)
  have hhom : ∀ x : G, Nonempty (x₀ ⟶ x) :=
    (Groupoid.isPreconnected_iff_forall_nonempty_hom G).mp inferInstance x₀
  let α : ∀ x : G, (x₀ ⟶ x) := fun x ↦
    if h : x = x₀ then eqToHom h.symm else Classical.choice (hhom x)
  have hα : α x₀ = 𝟙 x₀ := by simp [α]
  exact ⟨x₀, α, hα, splitIsoFunctor_comp_splitIsoInv x₀ α,
    splitIsoInv_comp_splitIsoFunctor x₀ α, splitIsoInv_comp_snd x₀ α⟩

end GroupoidExactSequence

attribute [nolint defsWithUnderscore] anchorFunctor isotropySubgroupoid splitEquivalence
  splitIsoFunctor splitIsoInv

end Papers.arxiv_2205_00170
