module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Magnus Hellstrøm-Finnsen, "Hochschild
   Cohomology, Monoid Objects and Monoidal Categories", arXiv:2201.09401v1,
   https://arxiv.org/abs/2201.09401, DOI: https://doi.org/10.1007/s41980-020-00443-0. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import TauCeti.AlgebraicTopology.SimplexCategory.GeneratorsRelations

/-!
# Cosimplicial Presentations of the Simplex Category

Formalization of the simplex-category foundations and the presentation of cosimplicial objects by
coface and codegeneracy operations from Section 3 of Magnus Hellstrøm-Finnsen, *Hochschild
Cohomology, Monoid Objects and Monoidal Categories* (`arXiv:2201.09401v1`,
`hochschild_bims_jul_rev_submission.tex`).

All declarations reside in `namespace Papers.arxiv_2201_09401`.

## Main declarations

- `Papers.arxiv_2201_09401.Simplex.LinearQuiver`,
  `Papers.arxiv_2201_09401.Simplex.linearQuiverPathsIsoFin`,
  `Papers.arxiv_2201_09401.Simplex.linearQuiverPathsEquivFin`,
  `Papers.arxiv_2201_09401.Simplex.toPathCat`,
  `Papers.arxiv_2201_09401.Simplex.toPathCatIsoToCat`,
  `Papers.arxiv_2201_09401.Simplex.homEquivPathFunctor`:
  equivalence between the simplex category and the category of free path categories on finite
  linear single-arrowed directed quivers.
- `Papers.arxiv_2201_09401.Simplex.δ_toOrderHom_apply_lt`,
  `Papers.arxiv_2201_09401.Simplex.δ_toOrderHom_apply_ge`,
  `Papers.arxiv_2201_09401.Simplex.eq_δ_iff_injective_forall_ne`:
  piecewise description and characterization of face maps as unique injective maps missing a vertex.
- `Papers.arxiv_2201_09401.Simplex.σ_toOrderHom_apply_le`,
  `Papers.arxiv_2201_09401.Simplex.σ_toOrderHom_apply_gt`,
  `Papers.arxiv_2201_09401.Simplex.eq_σ_iff_surjective_exists_ne`:
  piecewise description and characterization of degeneracy maps as unique surjective maps
  identifying two vertices at a target index.
- `Papers.arxiv_2201_09401.Simplex.delta_two_comp_sigma_zero_ne`:
  counterexample witnessing the index-order slip in the third cosimplicial identity of the source.
- `Papers.arxiv_2201_09401.Cosimplicial.cosimplicialIdentities`:
  necessity of the six cosimplicial identities for any cosimplicial object.
- `Papers.arxiv_2201_09401.Cosimplicial.ofIdentities`,
  `Papers.arxiv_2201_09401.Cosimplicial.ofIdentities_obj_mk`,
  `Papers.arxiv_2201_09401.Cosimplicial.ofIdentities_δ`,
  `Papers.arxiv_2201_09401.Cosimplicial.ofIdentities_σ`:
  sufficiency of the cosimplicial identities, lifting to a `CosimplicialObject C` via
  `Quotient.lift`, `Paths.lift`, and `SimplexCategoryGenRel.fromSimplexCategory`.
- `Papers.arxiv_2201_09401.Cosimplicial.natTransOfDeltaSigma`,
  `Papers.arxiv_2201_09401.Cosimplicial.natTransOfDeltaSigma_app`,
  `Papers.arxiv_2201_09401.Cosimplicial.natTransOfDeltaSigma_app_mk`,
  `Papers.arxiv_2201_09401.Cosimplicial.hom_ext_of_δ_σ`,
  `Papers.arxiv_2201_09401.Cosimplicial.isoOfComponents`,
  `Papers.arxiv_2201_09401.Cosimplicial.ofIdentitiesIso`:
  uniqueness and functoriality for morphisms and isomorphisms of cosimplicial objects via coface
  and codegeneracy compatibility.

## Source correspondence

Corresponds to `hochschild_bims_jul_rev_submission.tex`, Section 3
(lines 1475–1548):
- Definition 3.1 (lines 1475–1481): formalized by Mathlib's `SimplexCategory`,
  `SimplexCategory.skeletalEquivalence`, `CategoryTheory.CosimplicialObject`, and `A ^⦋n⦌`.
- Remark 3.2 (lines 1487–1489): `Papers.arxiv_2201_09401.Simplex.LinearQuiver`,
  `Papers.arxiv_2201_09401.Simplex.linearQuiverPathsEquivFin`,
  `Papers.arxiv_2201_09401.Simplex.toPathCat`,
  `Papers.arxiv_2201_09401.Simplex.toPathCatIsoToCat`, and
  `Papers.arxiv_2201_09401.Simplex.homEquivPathFunctor`.
- Definition 3.3 (lines 1497–1514):
  `Papers.arxiv_2201_09401.Simplex.δ_toOrderHom_apply_lt`,
  `Papers.arxiv_2201_09401.Simplex.δ_toOrderHom_apply_ge`,
  `Papers.arxiv_2201_09401.Simplex.eq_δ_iff_injective_forall_ne`,
  `Papers.arxiv_2201_09401.Simplex.σ_toOrderHom_apply_le`,
  `Papers.arxiv_2201_09401.Simplex.σ_toOrderHom_apply_gt`, and
  `Papers.arxiv_2201_09401.Simplex.eq_σ_iff_surjective_exists_ne`.
- Proposition 3.4 (lines 1522–1544):
  `Papers.arxiv_2201_09401.Cosimplicial.cosimplicialIdentities`,
  `Papers.arxiv_2201_09401.Cosimplicial.ofIdentities`,
  `Papers.arxiv_2201_09401.Cosimplicial.ofIdentities_obj_mk`,
  `Papers.arxiv_2201_09401.Cosimplicial.ofIdentities_δ`,
  `Papers.arxiv_2201_09401.Cosimplicial.ofIdentities_σ`,
  `Papers.arxiv_2201_09401.Cosimplicial.natTransOfDeltaSigma`,
  `Papers.arxiv_2201_09401.Cosimplicial.hom_ext_of_δ_σ`,
  `Papers.arxiv_2201_09401.Cosimplicial.isoOfComponents`, and
  `Papers.arxiv_2201_09401.Cosimplicial.ofIdentitiesIso`.
- Definition 3.5 (lines 1546–1548): the six cosimplicial identities recorded by
  `Papers.arxiv_2201_09401.Cosimplicial.cosimplicialIdentities`.
-/

public section

namespace Papers.arxiv_2201_09401

open CategoryTheory SimplexCategory

open scoped Simplicial

namespace Simplex

section LinearQuiver

/-- The linear single-arrowed directed quiver on `n + 1` vertices `0 → 1 → ⋯ → n`. -/
@[expose, nolint defsWithUnderscore] def LinearQuiver (n : ℕ) : Type :=
  Fin (n + 1)

namespace LinearQuiver

/-- Embed a vertex `i : Fin (n + 1)` into `LinearQuiver n`. -/
@[expose, nolint defsWithUnderscore] def mk {n : ℕ} (i : Fin (n + 1)) : LinearQuiver n :=
  i

/-- Project a vertex of `LinearQuiver n` back to `Fin (n + 1)`. -/
@[expose, nolint defsWithUnderscore] def val {n : ℕ} (x : LinearQuiver n) : Fin (n + 1) :=
  x

@[simp]
lemma val_mk {n : ℕ} (i : Fin (n + 1)) : (mk i).val = i :=
  rfl

@[simp]
lemma mk_val {n : ℕ} (x : LinearQuiver n) : mk x.val = x :=
  rfl

@[ext]
lemma ext {n : ℕ} {x y : LinearQuiver n} (h : x.val = y.val) : x = y :=
  h

/-- The single-arrow quiver structure on `LinearQuiver n`, with an arrow `i ⟶ j` iff
`i + 1 = j`. -/
@[nolint defsWithUnderscore]
instance instQuiver (n : ℕ) : Quiver (LinearQuiver n) where
  Hom i j := PLift (i.val.val + 1 = j.val.val)

/-- There is at most one arrow between any two vertices of `LinearQuiver n`. -/
instance instSubsingletonHom {n : ℕ} (i j : LinearQuiver n) : Subsingleton (i ⟶ j) :=
  ⟨fun ⟨_⟩ ⟨_⟩ ↦ rfl⟩

private lemma path_length_add {n : ℕ} {x y : LinearQuiver n} (p : Quiver.Path x y) :
    x.val.val + p.length = y.val.val := by
  induction p with
  | nil => rfl
  | @cons _ _ _ e ih =>
    have hstep := e.down
    simp only [Quiver.Path.length_cons]
    omega

private lemma path_subsingleton {n : ℕ} {x y : LinearQuiver n}
    (p q : Quiver.Path x y) : p = q := by
  induction p with
  | nil =>
    cases q with
    | nil => rfl
    | @cons z _ q' e' =>
      have hp := path_length_add (q'.cons e')
      simp only [Quiver.Path.length_cons] at hp
      omega
  | @cons z _ p' e ih =>
    cases q with
    | nil =>
      have hp := path_length_add (p'.cons e)
      simp only [Quiver.Path.length_cons] at hp
      omega
    | @cons z' _ q' e' =>
      have h1 := e.down
      have h2 := e'.down
      obtain rfl : z = z' := LinearQuiver.ext (Fin.ext (by omega))
      congr 1
      · exact ih q'
      · exact Subsingleton.elim e e'

/-- The free category `Paths (LinearQuiver n)` is thin. -/
instance instSubsingletonPathsHom {n : ℕ} (x y : Paths (LinearQuiver n)) :
    Subsingleton (x ⟶ y) :=
  ⟨fun p q ↦ path_subsingleton (x := x) (y := y) p q⟩

/-- Build the directed path in `LinearQuiver n` from `i` to `i + k` when `i + k ≤ n`. -/
@[expose, nolint defsWithUnderscore] def pathOfAdd {n : ℕ} (i : Fin (n + 1)) :
    ∀ k : ℕ, (h : i.val + k ≤ n) →
      ((Paths.of (LinearQuiver n)).obj (mk i) ⟶
        (Paths.of (LinearQuiver n)).obj (mk ⟨i.val + k, Nat.lt_succ_of_le h⟩))
  | 0, _ => Quiver.Path.nil
  | k + 1, hk =>
    (pathOfAdd i k (Nat.le_of_succ_le hk)).cons
      (PLift.up (by simp [val_mk, Nat.add_assoc]))

/-- The unique directed path in `LinearQuiver n` from `i` to `j` when `i ≤ j`. -/
@[expose, nolint defsWithUnderscore] def pathOfLe {n : ℕ} {i j : Fin (n + 1)} (h : i ≤ j) :
    ((Paths.of (LinearQuiver n)).obj (mk i) ⟶ (Paths.of (LinearQuiver n)).obj (mk j)) :=
  pathOfAdd i (j.val - i.val) (by
    have hj : j.val ≤ n := Nat.le_of_lt_succ j.isLt
    have hij : i.val ≤ j.val := Fin.le_iff_val_le_val.mp h
    omega) ≫
  eqToHom (by
    have hij : i.val ≤ j.val := Fin.le_iff_val_le_val.mp h
    have hsub : i.val + (j.val - i.val) = j.val := Nat.add_sub_of_le hij
    congr 1
    apply LinearQuiver.ext
    apply Fin.ext
    simp [val_mk, hsub])

/-- The canonical functor from the free path category of `LinearQuiver n` to `Fin (n + 1)`. -/
@[expose, nolint defsWithUnderscore]
def pathsToFin (n : ℕ) : Paths (LinearQuiver n) ⥤ Fin (n + 1) :=
  Paths.lift
    { obj := fun x ↦ x.val
      map := fun e ↦ homOfLE (Fin.le_iff_val_le_val.mpr (by have := e.down; omega)) }

/-- The canonical functor from `Fin (n + 1)` to the free path category of `LinearQuiver n`. -/
@[expose, nolint defsWithUnderscore]
def finToPaths (n : ℕ) : Fin (n + 1) ⥤ Paths (LinearQuiver n) where
  obj i := (Paths.of (LinearQuiver n)).obj (mk i)
  map f := pathOfLe (leOfHom f)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

@[simp]
lemma pathsToFin_obj {n : ℕ} (x : Paths (LinearQuiver n)) :
    (pathsToFin n).obj x = x.val :=
  rfl

@[simp]
lemma finToPaths_obj {n : ℕ} (i : Fin (n + 1)) :
    (finToPaths n).obj i = (Paths.of (LinearQuiver n)).obj (mk i) :=
  rfl

end LinearQuiver

private lemma functor_ext_of_subsingleton {C D : Type*} [Category* C] [Category* D]
    [∀ x y : D, Subsingleton (x ⟶ y)] {F G : C ⥤ D} (h : ∀ x, F.obj x = G.obj x) :
    F = G :=
  CategoryTheory.Functor.ext h fun _ _ _ ↦ Subsingleton.elim _ _

/-- The free category on `LinearQuiver n` is isomorphic in `Cat` to the ordinal `Fin (n + 1)`. -/
@[nolint defsWithUnderscore]
def linearQuiverPathsIsoFin (n : ℕ) :
    Cat.of (Paths (LinearQuiver n)) ≅ Cat.of (Fin (n + 1)) where
  hom := (LinearQuiver.pathsToFin n).toCatHom
  inv := (LinearQuiver.finToPaths n).toCatHom
  hom_inv_id := by
    apply Cat.Hom.ext
    exact functor_ext_of_subsingleton (D := Paths (LinearQuiver n)) fun _ ↦ rfl
  inv_hom_id := by
    apply Cat.Hom.ext
    exact functor_ext_of_subsingleton (D := Fin (n + 1)) fun _ ↦ rfl

/-- The free category on `LinearQuiver n` is equivalent to the preorder category `Fin (n + 1)`. -/
@[nolint defsWithUnderscore]
def linearQuiverPathsEquivFin (n : ℕ) : Paths (LinearQuiver n) ≌ Fin (n + 1) where
  functor := LinearQuiver.pathsToFin n
  inverse := LinearQuiver.finToPaths n
  unitIso := NatIso.ofComponents (fun _ ↦ eqToIso rfl) fun _ ↦ Subsingleton.elim _ _
  counitIso := NatIso.ofComponents (fun _ ↦ eqToIso rfl) fun _ ↦ Subsingleton.elim _ _

/-- The functor sending `⦋n⦌` to the free category on the linear quiver on `n + 1` vertices. -/
@[expose, nolint defsWithUnderscore] def toPathCat : SimplexCategory ⥤ Cat.{0} where
  obj a := Cat.of (Paths (LinearQuiver a.len))
  map {a b} f :=
    (LinearQuiver.pathsToFin a.len ⋙ (homEquivFunctor f) ⋙
      LinearQuiver.finToPaths b.len).toCatHom
  map_id a := by
    apply Cat.Hom.ext
    exact CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦
      @Subsingleton.elim _ (LinearQuiver.instSubsingletonPathsHom _ _) _ _
  map_comp {a _ c} _ _ := by
    apply Cat.Hom.ext
    exact CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦
      @Subsingleton.elim _ (LinearQuiver.instSubsingletonPathsHom _ _) _ _

/-- `toPathCat` is naturally isomorphic to `SimplexCategory.toCat`. -/
@[nolint defsWithUnderscore]
def toPathCatIsoToCat : toPathCat ≅ toCat :=
  NatIso.ofComponents (fun a ↦ linearQuiverPathsIsoFin a.len) fun {a b} _ ↦ by
    apply Cat.Hom.ext
    exact functor_ext_of_subsingleton (D := Fin (b.len + 1)) fun _ ↦ rfl

/-- Morphisms `a ⟶ b` in `SimplexCategory` correspond bijectively to functors
`Paths (LinearQuiver a.len) ⥤ Paths (LinearQuiver b.len)`. -/
@[expose, nolint defsWithUnderscore] def homEquivPathFunctor {a b : SimplexCategory} :
    (a ⟶ b) ≃ (Paths (LinearQuiver a.len) ⥤ Paths (LinearQuiver b.len)) where
  toFun f := (toPathCat.map f).toFunctor
  invFun F :=
    homEquivFunctor.symm
      (LinearQuiver.finToPaths a.len ⋙ F ⋙ LinearQuiver.pathsToFin b.len)
  left_inv f := by
    ext i
    rfl
  right_inv F :=
    CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦
      @Subsingleton.elim _ (LinearQuiver.instSubsingletonPathsHom _ _) _ _

@[simp]
lemma homEquivPathFunctor_id (a : SimplexCategory) :
    homEquivPathFunctor (𝟙 a) = 𝟭 (Paths (LinearQuiver a.len)) :=
  functor_ext_of_subsingleton (D := Paths (LinearQuiver a.len)) fun _ ↦ rfl

@[simp]
lemma homEquivPathFunctor_comp {a b c : SimplexCategory} (f : a ⟶ b) (g : b ⟶ c) :
    homEquivPathFunctor (f ≫ g) = homEquivPathFunctor f ⋙ homEquivPathFunctor g :=
  functor_ext_of_subsingleton (D := Paths (LinearQuiver c.len)) fun _ ↦ rfl

/-- `SimplexCategory.toPathCat` is full. -/
instance : toPathCat.Full where
  map_surjective {_ _} F := ⟨homEquivPathFunctor.symm F.toFunctor, by
    apply Cat.Hom.ext
    exact homEquivPathFunctor.apply_symm_apply F.toFunctor⟩

/-- `SimplexCategory.toPathCat` is faithful. -/
instance : toPathCat.Faithful where
  map_injective {_ _ _ _} h :=
    homEquivPathFunctor.injective (congrArg Cat.Hom.toFunctor h)

end LinearQuiver

section FaceAndDegeneracyFormulas

/-- Piecewise formula for the `i`-th face map below the omitted vertex `i`. -/
lemma δ_toOrderHom_apply_lt {k : ℕ} (i : Fin (k + 2)) (j : Fin (k + 1))
    (h : j.val < i.val) :
    ((δ i).toOrderHom j).val = j.val := by
  have hlt : j.castSucc < i := Fin.lt_def.mpr h
  change (i.succAbove j).val = j.val
  rw [Fin.succAbove_of_castSucc_lt i j hlt, Fin.val_castSucc]

/-- Piecewise formula for the `i`-th face map at or above the omitted vertex `i`. -/
lemma δ_toOrderHom_apply_ge {k : ℕ} (i : Fin (k + 2)) (j : Fin (k + 1))
    (h : i.val ≤ j.val) :
    ((δ i).toOrderHom j).val = j.val + 1 := by
  have hle : i ≤ j.castSucc := Fin.le_iff_val_le_val.mpr h
  change (i.succAbove j).val = j.val + 1
  rw [Fin.succAbove_of_le_castSucc i j hle, Fin.val_succ]

/-- `δ i` is the unique morphism `⦋k⦌ ⟶ ⦋k + 1⦌` that is injective and misses `i`. -/
theorem eq_δ_iff_injective_forall_ne {k : ℕ} (f : ⦋k⦌ ⟶ ⦋k + 1⦌) (i : Fin (k + 2)) :
    f = δ i ↔ Function.Injective f.toOrderHom ∧ ∀ j : Fin (k + 1), f.toOrderHom j ≠ i := by
  constructor
  · rintro rfl
    refine ⟨(SimplexCategory.mono_iff_injective).mp inferInstance, ?_⟩
    intro j
    exact Fin.succAbove_ne i j
  · rintro ⟨hinj, hmiss⟩
    have hm : Mono f := SimplexCategory.mono_iff_injective.mpr hinj
    obtain ⟨i', rfl⟩ := eq_δ_of_mono f
    have hii : i = i' := by
      by_contra hne
      obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hne
      exact hmiss j hj
    rw [hii]

/-- Piecewise formula for the `i`-th degeneracy map at or below `i`. -/
lemma σ_toOrderHom_apply_le {k : ℕ} (i : Fin (k + 1)) (j : Fin (k + 2))
    (h : j.val ≤ i.val) :
    ((σ i).toOrderHom j).val = j.val := by
  have hle : j ≤ i.castSucc := Fin.le_iff_val_le_val.mpr h
  change (i.predAbove j).val = j.val
  rw [Fin.predAbove_of_le_castSucc i j hle, Fin.coe_castPred]

/-- Piecewise formula for the `i`-th degeneracy map above `i`. -/
lemma σ_toOrderHom_apply_gt {k : ℕ} (i : Fin (k + 1)) (j : Fin (k + 2))
    (h : i.val < j.val) :
    ((σ i).toOrderHom j).val = j.val - 1 := by
  have hlt : i.castSucc < j := Fin.lt_def.mpr h
  change (i.predAbove j).val = j.val - 1
  rw [Fin.predAbove_of_castSucc_lt i j hlt, Fin.val_pred]

/-- `σ i` is the unique morphism `⦋k + 1⦌ ⟶ ⦋k⦌` that is surjective and sends two distinct
elements to `i`. -/
theorem eq_σ_iff_surjective_exists_ne {k : ℕ} (f : ⦋k + 1⦌ ⟶ ⦋k⦌) (i : Fin (k + 1)) :
    f = σ i ↔
      Function.Surjective f.toOrderHom ∧
        ∃ x y : Fin (k + 2), x ≠ y ∧ f.toOrderHom x = i ∧ f.toOrderHom y = i := by
  constructor
  · rintro rfl
    refine ⟨epi_iff_surjective.mp inferInstance, i.castSucc, i.succ,
      Fin.ne_of_lt Fin.castSucc_lt_succ, ?_, ?_⟩
    · exact Fin.predAbove_castSucc_self i
    · exact Fin.predAbove_succ_self i
  · rintro ⟨hsurj, x, y, hxy, hx, hy⟩
    have he : Epi f := epi_iff_surjective.mpr hsurj
    obtain ⟨j, rfl⟩ := eq_σ_of_epi f
    suffices hj : j = i by rw [hj]
    apply Fin.ext
    wlog hlt : x.val < y.val generalizing x y
    · exact this y x hxy.symm hy hx (lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_iff.mpr hxy).symm)
    by_cases hxj : x.val ≤ j.val <;> by_cases hyj : y.val ≤ j.val
    · have h1 := (σ_toOrderHom_apply_le j x hxj).symm.trans (congrArg Fin.val hx)
      have h2 := (σ_toOrderHom_apply_le j y hyj).symm.trans (congrArg Fin.val hy)
      omega
    · have h1 := (σ_toOrderHom_apply_le j x hxj).symm.trans (congrArg Fin.val hx)
      have h2 := (σ_toOrderHom_apply_gt j y (lt_of_not_ge hyj)).symm.trans (congrArg Fin.val hy)
      omega
    · omega
    · have h1 := (σ_toOrderHom_apply_gt j x (lt_of_not_ge hxj)).symm.trans (congrArg Fin.val hx)
      have h2 := (σ_toOrderHom_apply_gt j y (lt_of_not_ge hyj)).symm.trans (congrArg Fin.val hy)
      omega

/-- Counterexample witnessing that `δ 2 ≫ σ 0 ≠ δ 0 ≫ σ 1` in `⦋1⦌ ⟶ ⦋1⦌`, refuting the
reversed composition order `σ^j δ^i = σ^{i-1} δ^j` for `i > j + 1`. -/
theorem delta_two_comp_sigma_zero_ne :
    δ (2 : Fin 3) ≫ σ (0 : Fin 2) ≠ δ (0 : Fin 3) ≫ σ (1 : Fin 2) := by
  intro h
  have hv := congrArg (fun f : ⦋1⦌ ⟶ ⦋1⦌ ↦ (f.toOrderHom 0).val) h
  have hl : ((δ (2 : Fin 3) ≫ σ (0 : Fin 2)).toOrderHom 0).val = 0 := by
    simp [δ, σ]
  have hr : ((δ (0 : Fin 3) ≫ σ (1 : Fin 2)).toOrderHom 0).val = 1 := by
    simp [δ, σ, Fin.predAbove]
  omega

end FaceAndDegeneracyFormulas

end Simplex

namespace Cosimplicial

variable {C : Type*} [Category* C]

/-- Necessity of the six cosimplicial identities for any cosimplicial object `A`. -/
theorem cosimplicialIdentities (A : CosimplicialObject C) :
    (∀ {n : ℕ} {i j : Fin (n + 2)}, i ≤ j →
      A.δ i ≫ A.δ j.succ = A.δ j ≫ A.δ i.castSucc) ∧
    (∀ {n : ℕ} {i j : Fin (n + 1)}, i ≤ j →
      A.σ i.castSucc ≫ A.σ j = A.σ j.succ ≫ A.σ i) ∧
    (∀ {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 1)}, i ≤ j.castSucc →
      A.δ i.castSucc ≫ A.σ j.succ = A.σ j ≫ A.δ i) ∧
    (∀ {n : ℕ} (i : Fin (n + 1)), A.δ i.castSucc ≫ A.σ i = 𝟙 (A ^⦋n⦌)) ∧
    (∀ {n : ℕ} (i : Fin (n + 1)), A.δ i.succ ≫ A.σ i = 𝟙 (A ^⦋n⦌)) ∧
    (∀ {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 1)}, j.castSucc < i →
      A.δ i.succ ≫ A.σ j.castSucc = A.σ j ≫ A.δ i) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n i j h
    exact A.δ_comp_δ h
  · intro n i j h
    exact A.σ_comp_σ h
  · intro n i j h
    exact A.δ_comp_σ_of_le h
  · intro n i
    exact A.δ_comp_σ_self
  · intro n i
    exact A.δ_comp_σ_succ
  · intro n i j h
    exact A.δ_comp_σ_of_gt h

/-- Prefunctor from `FreeSimplexQuiver` sending `n` to `obj n` and `δ`/`σ` to the given
coface and codegeneracy morphisms. -/
@[expose, nolint defsWithUnderscore] def ofIdentitiesPrefunctor (obj : ℕ → C)
    (δ : ∀ n, Fin (n + 2) → (obj n ⟶ obj (n + 1)))
    (σ : ∀ n, Fin (n + 1) → (obj (n + 1) ⟶ obj n)) :
    FreeSimplexQuiver ⥤q C where
  obj x := obj (FreeSimplexQuiver.len x)
  map {_ _} f := FreeSimplexQuiver.Hom.casesOn
    (motive := fun x y _ ↦ obj (FreeSimplexQuiver.len x) ⟶ obj (FreeSimplexQuiver.len y)) f
    (fun {n} i ↦
      @eqToHom C _ (obj (FreeSimplexQuiver.mk n).len) (obj n)
        (by dsimp only [FreeSimplexQuiver.len, FreeSimplexQuiver.mk]) ≫
        δ n i ≫
        @eqToHom C _ (obj (n + 1)) (obj (FreeSimplexQuiver.mk (n + 1)).len)
          (by dsimp only [FreeSimplexQuiver.len, FreeSimplexQuiver.mk]))
    (fun {n} i ↦
      @eqToHom C _ (obj (FreeSimplexQuiver.mk (n + 1)).len) (obj (n + 1))
        (by dsimp only [FreeSimplexQuiver.len, FreeSimplexQuiver.mk]) ≫
        σ n i ≫
        @eqToHom C _ (obj n) (obj (FreeSimplexQuiver.mk n).len)
          (by dsimp only [FreeSimplexQuiver.len, FreeSimplexQuiver.mk]))

private lemma ofIdentitiesPrefunctor_map_δ (obj : ℕ → C)
    (δ : ∀ n, Fin (n + 2) → (obj n ⟶ obj (n + 1)))
    (σ : ∀ n, Fin (n + 1) → (obj (n + 1) ⟶ obj n))
    {n : ℕ} (i : Fin (n + 2)) :
    (Paths.lift (ofIdentitiesPrefunctor obj δ σ)).map
      ((Paths.of FreeSimplexQuiver).map (FreeSimplexQuiver.δ i)) =
      @eqToHom C _ (obj (FreeSimplexQuiver.mk n).len) (obj n)
        (by dsimp only [FreeSimplexQuiver.len, FreeSimplexQuiver.mk]) ≫
        δ n i ≫
        @eqToHom C _ (obj (n + 1)) (obj (FreeSimplexQuiver.mk (n + 1)).len)
          (by dsimp only [FreeSimplexQuiver.len, FreeSimplexQuiver.mk]) :=
  Paths.lift_toPath (ofIdentitiesPrefunctor obj δ σ) (FreeSimplexQuiver.δ i)

private lemma ofIdentitiesPrefunctor_map_σ (obj : ℕ → C)
    (δ : ∀ n, Fin (n + 2) → (obj n ⟶ obj (n + 1)))
    (σ : ∀ n, Fin (n + 1) → (obj (n + 1) ⟶ obj n))
    {n : ℕ} (i : Fin (n + 1)) :
    (Paths.lift (ofIdentitiesPrefunctor obj δ σ)).map
      ((Paths.of FreeSimplexQuiver).map (FreeSimplexQuiver.σ i)) =
      @eqToHom C _ (obj (FreeSimplexQuiver.mk (n + 1)).len) (obj (n + 1))
        (by dsimp only [FreeSimplexQuiver.len, FreeSimplexQuiver.mk]) ≫
        σ n i ≫
        @eqToHom C _ (obj n) (obj (FreeSimplexQuiver.mk n).len)
          (by dsimp only [FreeSimplexQuiver.len, FreeSimplexQuiver.mk]) :=
  Paths.lift_toPath (ofIdentitiesPrefunctor obj δ σ) (FreeSimplexQuiver.σ i)

/-- Functor on `SimplexCategoryGenRel` lifting coface and codegeneracy operations satisfying the
six cosimplicial identities. -/
@[expose, nolint defsWithUnderscore] def ofIdentitiesGenRel (obj : ℕ → C)
    (δ : ∀ n, Fin (n + 2) → (obj n ⟶ obj (n + 1)))
    (σ : ∀ n, Fin (n + 1) → (obj (n + 1) ⟶ obj n))
    (hδδ : ∀ {n} {i j : Fin (n + 2)}, i ≤ j →
      δ n i ≫ δ (n + 1) j.succ = δ n j ≫ δ (n + 1) i.castSucc)
    (hδσ_le : ∀ {n} {i : Fin (n + 2)} {j : Fin (n + 1)}, i ≤ j.castSucc →
      δ (n + 1) i.castSucc ≫ σ (n + 1) j.succ = σ n j ≫ δ n i)
    (hδσ_self : ∀ {n} (i : Fin (n + 1)), δ n i.castSucc ≫ σ n i = 𝟙 (obj n))
    (hδσ_succ : ∀ {n} (i : Fin (n + 1)), δ n i.succ ≫ σ n i = 𝟙 (obj n))
    (hδσ_gt : ∀ {n} {i : Fin (n + 2)} {j : Fin (n + 1)}, j.castSucc < i →
      δ (n + 1) i.succ ≫ σ (n + 1) j.castSucc = σ n j ≫ δ n i)
    (hσσ : ∀ {n} {i j : Fin (n + 1)}, i ≤ j →
      σ (n + 1) i.castSucc ≫ σ n j = σ (n + 1) j.succ ≫ σ n i) :
    SimplexCategoryGenRel ⥤ C :=
  CategoryTheory.Quotient.lift FreeSimplexQuiver.homRel
    (Paths.lift (ofIdentitiesPrefunctor obj δ σ)) (by
      rintro _ _ _ _ h
      cases h with
      | δ_comp_δ H =>
        simp only [Functor.map_comp, ofIdentitiesPrefunctor_map_δ]
        dsimp only [Paths.lift, Paths.of, ofIdentitiesPrefunctor,
          FreeSimplexQuiver.len, FreeSimplexQuiver.mk]
        simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using hδδ H
      | δ_comp_σ_of_le H =>
        simp only [Functor.map_comp, ofIdentitiesPrefunctor_map_δ, ofIdentitiesPrefunctor_map_σ]
        dsimp only [Paths.lift, Paths.of, ofIdentitiesPrefunctor,
          FreeSimplexQuiver.len, FreeSimplexQuiver.mk]
        simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using hδσ_le H
      | δ_comp_σ_self =>
        simp only [Functor.map_comp, CategoryTheory.Functor.map_id,
          ofIdentitiesPrefunctor_map_δ, ofIdentitiesPrefunctor_map_σ]
        dsimp only [Paths.lift, Paths.of, ofIdentitiesPrefunctor,
          FreeSimplexQuiver.len, FreeSimplexQuiver.mk]
        simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using hδσ_self _
      | δ_comp_σ_succ =>
        simp only [Functor.map_comp, CategoryTheory.Functor.map_id,
          ofIdentitiesPrefunctor_map_δ, ofIdentitiesPrefunctor_map_σ]
        dsimp only [Paths.lift, Paths.of, ofIdentitiesPrefunctor,
          FreeSimplexQuiver.len, FreeSimplexQuiver.mk]
        simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using hδσ_succ _
      | δ_comp_σ_of_gt H =>
        simp only [Functor.map_comp, ofIdentitiesPrefunctor_map_δ, ofIdentitiesPrefunctor_map_σ]
        dsimp only [Paths.lift, Paths.of, ofIdentitiesPrefunctor,
          FreeSimplexQuiver.len, FreeSimplexQuiver.mk]
        simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using hδσ_gt H
      | σ_comp_σ H =>
        simp only [Functor.map_comp, ofIdentitiesPrefunctor_map_σ]
        dsimp only [Paths.lift, Paths.of, ofIdentitiesPrefunctor,
          FreeSimplexQuiver.len, FreeSimplexQuiver.mk]
        simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using hσσ H)

/-- Construct a `CosimplicialObject C` from degreewise objects `obj n`, coface maps `δ n i`, and
codegeneracy maps `σ n i` satisfying the six cosimplicial identities. -/
@[expose, nolint defsWithUnderscore] noncomputable def ofIdentities (obj : ℕ → C)
    (δ : ∀ n, Fin (n + 2) → (obj n ⟶ obj (n + 1)))
    (σ : ∀ n, Fin (n + 1) → (obj (n + 1) ⟶ obj n))
    (hδδ : ∀ {n} {i j : Fin (n + 2)}, i ≤ j →
      δ n i ≫ δ (n + 1) j.succ = δ n j ≫ δ (n + 1) i.castSucc)
    (hδσ_le : ∀ {n} {i : Fin (n + 2)} {j : Fin (n + 1)}, i ≤ j.castSucc →
      δ (n + 1) i.castSucc ≫ σ (n + 1) j.succ = σ n j ≫ δ n i)
    (hδσ_self : ∀ {n} (i : Fin (n + 1)), δ n i.castSucc ≫ σ n i = 𝟙 (obj n))
    (hδσ_succ : ∀ {n} (i : Fin (n + 1)), δ n i.succ ≫ σ n i = 𝟙 (obj n))
    (hδσ_gt : ∀ {n} {i : Fin (n + 2)} {j : Fin (n + 1)}, j.castSucc < i →
      δ (n + 1) i.succ ≫ σ (n + 1) j.castSucc = σ n j ≫ δ n i)
    (hσσ : ∀ {n} {i j : Fin (n + 1)}, i ≤ j →
      σ (n + 1) i.castSucc ≫ σ n j = σ (n + 1) j.succ ≫ σ n i) :
    CosimplicialObject C :=
  SimplexCategoryGenRel.fromSimplexCategory ⋙
    ofIdentitiesGenRel obj δ σ hδδ hδσ_le hδσ_self hδσ_succ hδσ_gt hσσ

@[simp]
lemma ofIdentities_obj_mk (obj : ℕ → C)
    (δ : ∀ n, Fin (n + 2) → (obj n ⟶ obj (n + 1)))
    (σ : ∀ n, Fin (n + 1) → (obj (n + 1) ⟶ obj n))
    (hδδ : ∀ {n} {i j : Fin (n + 2)}, i ≤ j →
      δ n i ≫ δ (n + 1) j.succ = δ n j ≫ δ (n + 1) i.castSucc)
    (hδσ_le : ∀ {n} {i : Fin (n + 2)} {j : Fin (n + 1)}, i ≤ j.castSucc →
      δ (n + 1) i.castSucc ≫ σ (n + 1) j.succ = σ n j ≫ δ n i)
    (hδσ_self : ∀ {n} (i : Fin (n + 1)), δ n i.castSucc ≫ σ n i = 𝟙 (obj n))
    (hδσ_succ : ∀ {n} (i : Fin (n + 1)), δ n i.succ ≫ σ n i = 𝟙 (obj n))
    (hδσ_gt : ∀ {n} {i : Fin (n + 2)} {j : Fin (n + 1)}, j.castSucc < i →
      δ (n + 1) i.succ ≫ σ (n + 1) j.castSucc = σ n j ≫ δ n i)
    (hσσ : ∀ {n} {i j : Fin (n + 1)}, i ≤ j →
      σ (n + 1) i.castSucc ≫ σ n j = σ (n + 1) j.succ ≫ σ n i)
    (n : ℕ) :
    (ofIdentities obj δ σ hδδ hδσ_le hδσ_self hδσ_succ hδσ_gt hσσ).obj ⦋n⦌ = obj n :=
  rfl

@[simp]
lemma ofIdentities_δ (obj : ℕ → C)
    (δ : ∀ n, Fin (n + 2) → (obj n ⟶ obj (n + 1)))
    (σ : ∀ n, Fin (n + 1) → (obj (n + 1) ⟶ obj n))
    (hδδ : ∀ {n} {i j : Fin (n + 2)}, i ≤ j →
      δ n i ≫ δ (n + 1) j.succ = δ n j ≫ δ (n + 1) i.castSucc)
    (hδσ_le : ∀ {n} {i : Fin (n + 2)} {j : Fin (n + 1)}, i ≤ j.castSucc →
      δ (n + 1) i.castSucc ≫ σ (n + 1) j.succ = σ n j ≫ δ n i)
    (hδσ_self : ∀ {n} (i : Fin (n + 1)), δ n i.castSucc ≫ σ n i = 𝟙 (obj n))
    (hδσ_succ : ∀ {n} (i : Fin (n + 1)), δ n i.succ ≫ σ n i = 𝟙 (obj n))
    (hδσ_gt : ∀ {n} {i : Fin (n + 2)} {j : Fin (n + 1)}, j.castSucc < i →
      δ (n + 1) i.succ ≫ σ (n + 1) j.castSucc = σ n j ≫ δ n i)
    (hσσ : ∀ {n} {i j : Fin (n + 1)}, i ≤ j →
      σ (n + 1) i.castSucc ≫ σ n j = σ (n + 1) j.succ ≫ σ n i)
    (n : ℕ) (i : Fin (n + 2)) :
    (ofIdentities obj δ σ hδδ hδσ_le hδσ_self hδσ_succ hδσ_gt hσσ).δ i = δ n i := by
  dsimp only [CosimplicialObject.δ, ofIdentities, Functor.comp_map]
  rw [SimplexCategoryGenRel.fromSimplexCategory_map_δ]
  change (Paths.lift (ofIdentitiesPrefunctor obj δ σ)).map
    ((Paths.of FreeSimplexQuiver).map (FreeSimplexQuiver.δ i)) = δ n i
  rw [ofIdentitiesPrefunctor_map_δ]
  simp only [FreeSimplexQuiver.len, FreeSimplexQuiver.mk,
    eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

@[simp]
lemma ofIdentities_σ (obj : ℕ → C)
    (δ : ∀ n, Fin (n + 2) → (obj n ⟶ obj (n + 1)))
    (σ : ∀ n, Fin (n + 1) → (obj (n + 1) ⟶ obj n))
    (hδδ : ∀ {n} {i j : Fin (n + 2)}, i ≤ j →
      δ n i ≫ δ (n + 1) j.succ = δ n j ≫ δ (n + 1) i.castSucc)
    (hδσ_le : ∀ {n} {i : Fin (n + 2)} {j : Fin (n + 1)}, i ≤ j.castSucc →
      δ (n + 1) i.castSucc ≫ σ (n + 1) j.succ = σ n j ≫ δ n i)
    (hδσ_self : ∀ {n} (i : Fin (n + 1)), δ n i.castSucc ≫ σ n i = 𝟙 (obj n))
    (hδσ_succ : ∀ {n} (i : Fin (n + 1)), δ n i.succ ≫ σ n i = 𝟙 (obj n))
    (hδσ_gt : ∀ {n} {i : Fin (n + 2)} {j : Fin (n + 1)}, j.castSucc < i →
      δ (n + 1) i.succ ≫ σ (n + 1) j.castSucc = σ n j ≫ δ n i)
    (hσσ : ∀ {n} {i j : Fin (n + 1)}, i ≤ j →
      σ (n + 1) i.castSucc ≫ σ n j = σ (n + 1) j.succ ≫ σ n i)
    (n : ℕ) (i : Fin (n + 1)) :
    (ofIdentities obj δ σ hδδ hδσ_le hδσ_self hδσ_succ hδσ_gt hσσ).σ i = σ n i := by
  dsimp only [CosimplicialObject.σ, ofIdentities, Functor.comp_map]
  rw [SimplexCategoryGenRel.fromSimplexCategory_map_σ]
  change (Paths.lift (ofIdentitiesPrefunctor obj δ σ)).map
    ((Paths.of FreeSimplexQuiver).map (FreeSimplexQuiver.σ i)) = σ n i
  rw [ofIdentitiesPrefunctor_map_σ]
  simp only [FreeSimplexQuiver.len, FreeSimplexQuiver.mk,
    eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

/-- Construct a morphism `X ⟶ Y` of cosimplicial objects from a family of morphisms
`f n : X ^⦋n⦌ ⟶ Y ^⦋n⦌` commuting with all coface and codegeneracy maps. -/
@[expose, nolint defsWithUnderscore] def natTransOfDeltaSigma {X Y : CosimplicialObject C}
    (f : ∀ n : ℕ, X ^⦋n⦌ ⟶ Y ^⦋n⦌)
    (hδ : ∀ {n : ℕ} (i : Fin (n + 2)), X.δ i ≫ f (n + 1) = f n ≫ Y.δ i)
    (hσ : ∀ {n : ℕ} (i : Fin (n + 1)), X.σ i ≫ f n = f (n + 1) ≫ Y.σ i) :
    X ⟶ Y where
  app x := f x.len
  naturality {x y} g := by
    let W : MorphismProperty SimplexCategory :=
      fun a b u ↦ X.map u ≫ f b.len = f a.len ≫ Y.map u
    have hmult : W.IsMultiplicative :=
      { id_mem := fun a ↦ by simp [W]
        comp_mem := fun {a b c} u v hu hv ↦ by
          dsimp [W] at hu hv ⊢
          rw [X.map_comp, Y.map_comp, Category.assoc, hv, ← Category.assoc, hu, Category.assoc] }
    have hW := SimplexCategory.morphismProperty_eq_top W
      (fun {n} i ↦ hδ i)
      (fun {n} i ↦ hσ i)
    exact (hW ▸ trivial : W g)

/-- Component formula for `natTransOfDeltaSigma` at an arbitrary `x : SimplexCategory`. -/
lemma natTransOfDeltaSigma_app {X Y : CosimplicialObject C}
    (f : ∀ n : ℕ, X ^⦋n⦌ ⟶ Y ^⦋n⦌)
    (hδ : ∀ {n : ℕ} (i : Fin (n + 2)), X.δ i ≫ f (n + 1) = f n ≫ Y.δ i)
    (hσ : ∀ {n : ℕ} (i : Fin (n + 1)), X.σ i ≫ f n = f (n + 1) ≫ Y.σ i)
    (x : SimplexCategory) :
    (natTransOfDeltaSigma f hδ hσ).app x = f x.len :=
  rfl

@[simp]
lemma natTransOfDeltaSigma_app_mk {X Y : CosimplicialObject C}
    (f : ∀ n : ℕ, X ^⦋n⦌ ⟶ Y ^⦋n⦌)
    (hδ : ∀ {n : ℕ} (i : Fin (n + 2)), X.δ i ≫ f (n + 1) = f n ≫ Y.δ i)
    (hσ : ∀ {n : ℕ} (i : Fin (n + 1)), X.σ i ≫ f n = f (n + 1) ≫ Y.σ i)
    (n : ℕ) :
    (natTransOfDeltaSigma f hδ hσ).app ⦋n⦌ = f n :=
  rfl

/-- Two morphisms of cosimplicial objects are equal if they agree on all simplices `⦋n⦌`. -/
theorem hom_ext_of_δ_σ {X Y : CosimplicialObject C} (f g : X ⟶ Y)
    (h : ∀ n : ℕ, f.app ⦋n⦌ = g.app ⦋n⦌) : f = g :=
  CosimplicialObject.hom_ext f g fun ⟨n⟩ ↦ h n

/-- Construct an isomorphism `X ≅ Y` of cosimplicial objects from a family of isomorphisms
`e n : X ^⦋n⦌ ≅ Y ^⦋n⦌` commuting with all coface and codegeneracy maps. -/
@[expose, nolint defsWithUnderscore] def isoOfComponents {X Y : CosimplicialObject C}
    (e : ∀ n : ℕ, X ^⦋n⦌ ≅ Y ^⦋n⦌)
    (hδ : ∀ {n : ℕ} (i : Fin (n + 2)), X.δ i ≫ (e (n + 1)).hom = (e n).hom ≫ Y.δ i)
    (hσ : ∀ {n : ℕ} (i : Fin (n + 1)), X.σ i ≫ (e n).hom = (e (n + 1)).hom ≫ Y.σ i) :
    X ≅ Y :=
  NatIso.ofComponents (fun x ↦ e x.len) fun {_ _} g ↦
    (natTransOfDeltaSigma (fun n ↦ (e n).hom) hδ hσ).naturality g

/-- Forward component formula for `isoOfComponents` at `x : SimplexCategory`. -/
lemma isoOfComponents_hom_app {X Y : CosimplicialObject C}
    (e : ∀ n : ℕ, X ^⦋n⦌ ≅ Y ^⦋n⦌)
    (hδ : ∀ {n : ℕ} (i : Fin (n + 2)), X.δ i ≫ (e (n + 1)).hom = (e n).hom ≫ Y.δ i)
    (hσ : ∀ {n : ℕ} (i : Fin (n + 1)), X.σ i ≫ (e n).hom = (e (n + 1)).hom ≫ Y.σ i)
    (x : SimplexCategory) :
    (isoOfComponents e hδ hσ).hom.app x = (e x.len).hom :=
  rfl

/-- Inverse component formula for `isoOfComponents` at `x : SimplexCategory`. -/
lemma isoOfComponents_inv_app {X Y : CosimplicialObject C}
    (e : ∀ n : ℕ, X ^⦋n⦌ ≅ Y ^⦋n⦌)
    (hδ : ∀ {n : ℕ} (i : Fin (n + 2)), X.δ i ≫ (e (n + 1)).hom = (e n).hom ≫ Y.δ i)
    (hσ : ∀ {n : ℕ} (i : Fin (n + 1)), X.σ i ≫ (e n).hom = (e (n + 1)).hom ≫ Y.σ i)
    (x : SimplexCategory) :
    (isoOfComponents e hδ hσ).inv.app x = (e x.len).inv :=
  rfl

@[simp]
lemma isoOfComponents_hom_app_mk {X Y : CosimplicialObject C}
    (e : ∀ n : ℕ, X ^⦋n⦌ ≅ Y ^⦋n⦌)
    (hδ : ∀ {n : ℕ} (i : Fin (n + 2)), X.δ i ≫ (e (n + 1)).hom = (e n).hom ≫ Y.δ i)
    (hσ : ∀ {n : ℕ} (i : Fin (n + 1)), X.σ i ≫ (e n).hom = (e (n + 1)).hom ≫ Y.σ i)
    (n : ℕ) :
    (isoOfComponents e hδ hσ).hom.app ⦋n⦌ = (e n).hom :=
  rfl

@[simp]
lemma isoOfComponents_inv_app_mk {X Y : CosimplicialObject C}
    (e : ∀ n : ℕ, X ^⦋n⦌ ≅ Y ^⦋n⦌)
    (hδ : ∀ {n : ℕ} (i : Fin (n + 2)), X.δ i ≫ (e (n + 1)).hom = (e n).hom ≫ Y.δ i)
    (hσ : ∀ {n : ℕ} (i : Fin (n + 1)), X.σ i ≫ (e n).hom = (e (n + 1)).hom ≫ Y.σ i)
    (n : ℕ) :
    (isoOfComponents e hδ hσ).inv.app ⦋n⦌ = (e n).inv :=
  rfl

/-- Every cosimplicial object `A` is canonically isomorphic to `ofIdentities` applied to its
objects, coface maps, and codegeneracy maps. -/
@[nolint defsWithUnderscore]
noncomputable def ofIdentitiesIso (A : CosimplicialObject C) :
    ofIdentities (fun n ↦ A ^⦋n⦌) (fun _ ↦ A.δ) (fun _ ↦ A.σ)
      (fun h ↦ A.δ_comp_δ h) (fun h ↦ A.δ_comp_σ_of_le h) (fun _ ↦ A.δ_comp_σ_self)
      (fun _ ↦ A.δ_comp_σ_succ) (fun h ↦ A.δ_comp_σ_of_gt h) (fun h ↦ A.σ_comp_σ h) ≅ A :=
  isoOfComponents (fun _ ↦ Iso.refl _)
    (fun i ↦ by simp)
    (fun i ↦ by simp)

end Cosimplicial

end Papers.arxiv_2201_09401
