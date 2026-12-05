module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaiqiang Zhang, Xiankun Du,
   "Set-theoretical solutions to the Hom-Yang-Baxter equation and Hom-cycle sets",
   arXiv:2212.00274 (v1), https://arxiv.org/abs/2212.00274. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2212_00274.InvolutiveSolution
public import Papers.arxiv_2212_00274.HomLeftQuasigroup

/-!
# Hom-Cycle Sets and the Categorical Isomorphism $\mathsf{S}_{\mathrm{hybe}} \simeq \mathsf{HCS}$

This module formalizes the API and solution bridge for left Hom-cycle sets, the categories
$\mathsf{HCS}$ (`HomCycleSetCat`) and $\mathsf{S}_{\mathrm{hybe}}$ (`LNDIHomBraidCat`), the
categorical isomorphism $\mathsf{S}_{\mathrm{hybe}} \simeq \mathsf{HCS}$ (Theorem 4.2,
`\label{thlndihcs}`), the two-equation characterization of Hom-cycle sets (Theorem 4.3,
`\label{thhcs2}`), concrete families (Examples 4.4--4.6: permutation, constant-endomorphism, and
right-zero Hom-cycle sets), the $\alpha^2$-shift identity (Lemma 4.8, `\eqref{eqderives}`), the
mutual equivalence of the three Hom-cycle equations under $\alpha^2(x)\alpha(y) = x\alpha(y)$
(Lemma 4.9, `\label{Lemevquival}`), and the single-equation characterizations (Theorem 4.10),
strictly inside `namespace Papers.«arxiv-2212.00274»`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2212_00274

open YangBaxter
open scoped Papers.arxiv_2212_00274

/-! ### Section 1: Hom-Cycle Set API and Solution Bridges -/

namespace HomCycleSet
/-- Two `HomCycleSet` structures on `Q` coincide iff `*` and `hom` agree. -/
@[ext] theorem ext {Q : Type*} {c₁ c₂ : HomCycleSet Q}
    (hmul : ∀ x y : Q, @HMul.hMul Q Q Q (@instHMul Q c₁.toLeftQuasigroup.toMul) x y =
      @HMul.hMul Q Q Q (@instHMul Q c₂.toLeftQuasigroup.toMul) x y)
    (hhom : ∀ x : Q, @HomLeftQuasigroup.hom Q c₁.toHomLeftQuasigroup x =
      @HomLeftQuasigroup.hom Q c₂.toHomLeftQuasigroup x) : c₁ = c₂ := by
  cases c₁ with | @mk hq₁ _ _ _ => cases c₂ with | @mk hq₂ _ _ _ =>
    have hq : hq₁ = hq₂ := HomLeftQuasigroup.ext hmul hhom; subst hq; rfl

/-- Every `HomCycleSet` satisfies `IsHomCycleSet`. -/
theorem isHomCycleSet (Q : Type*) [HomCycleSet Q] :
    IsHomCycleSet Q HomLeftQuasigroup.hom :=
  ⟨HomLeftQuasigroup.hom_mul, hom_cycle_eq₁, hom_cycle_eq₂, hom_cycle_eq₃⟩
end HomCycleSet

/-- `(X, op, id)` is a Hom-cycle set iff `op` is a Rump cycle set operation. -/
@[simp high] theorem isHomCycleSetMul_id_iff {X : Type*} (op : X → X → X) :
    IsHomCycleSetMul op id ↔ IsCycleSetMul op := by
  simp only [isHomCycleSetMul_iff, isHomLeftQuasigroupMul_id_iff, isCycleSetMul_iff, id_eq]
  exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, h2, h2⟩⟩

/-- Every `HomCycleSet` satisfies `IsHomCycleSetMul`. -/
theorem HomCycleSet.isHomCycleSetMul (Q : Type*) [HomCycleSet Q] :
    IsHomCycleSetMul (fun x y : Q ↦ x * y) HomLeftQuasigroup.hom :=
  ⟨HomLeftQuasigroup.isHomLeftQuasigroupMul Q, HomCycleSet.hom_cycle_eq₁,
    HomCycleSet.hom_cycle_eq₂, HomCycleSet.hom_cycle_eq₃⟩

/-- Construct a `HomCycleSet` structure on `X` from `IsHomCycleSetMul op α`. -/
@[expose, instance_reducible] noncomputable def HomCycleSet.ofIsHomCycleSetMul
    {X : Type*} {op : X → X → X} {α : X → X} (h : IsHomCycleSetMul op α) : HomCycleSet X where
  toHomLeftQuasigroup := HomLeftQuasigroup.ofIsHomLeftQuasigroupMul h.1
  hom_cycle_eq₁ := h.2.1; hom_cycle_eq₂ := h.2.2.1; hom_cycle_eq₃ := h.2.2.2
@[simp] lemma HomCycleSet.ofIsHomCycleSetMul_mul {X : Type*} {op : X → X → X} {α : X → X}
    (h : IsHomCycleSetMul op α) (x y : X) :
    @HMul.hMul X X X (@instHMul X (ofIsHomCycleSetMul h).toLeftQuasigroup.toMul) x y = op x y := rfl
@[simp] lemma HomCycleSet.ofIsHomCycleSetMul_hom {X : Type*} {op : X → X → X} {α : X → X}
    (h : IsHomCycleSetMul op α) (x : X) :
    @HomLeftQuasigroup.hom X (ofIsHomCycleSetMul h).toHomLeftQuasigroup x = α x := rfl

private lemma isHomCycleSet_mp {P Q : Type*} [HomLeftQuasigroup P] [HomLeftQuasigroup Q]
    (φ : HomLeftQuasigroupEquiv P Q) (hP : IsHomCycleSet P HomLeftQuasigroup.hom) :
    IsHomCycleSet Q HomLeftQuasigroup.hom := by
  refine ⟨HomLeftQuasigroup.hom_mul, fun x y z ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · rw [← φ.apply_symm_apply x, ← φ.apply_symm_apply y, ← φ.apply_symm_apply z]
    simp only [← φ.map_hom, ← map_mul φ, hP.2.1]
  · rw [← φ.apply_symm_apply x, ← φ.apply_symm_apply y, ← φ.apply_symm_apply z]
    simp only [← φ.map_hom, ← map_mul φ, hP.2.2.1]
  · rw [← φ.apply_symm_apply x, ← φ.apply_symm_apply y, ← φ.apply_symm_apply z]
    simp only [← φ.map_hom, ← map_mul φ, hP.2.2.2]

/-- Invariance of `IsHomCycleSet` across `HomLeftQuasigroupEquiv`. -/
theorem HomLeftQuasigroupEquiv.isHomCycleSet_iff {A B : Type*}
    [HomLeftQuasigroup A] [HomLeftQuasigroup B] (e : HomLeftQuasigroupEquiv A B) :
    IsHomCycleSet A HomLeftQuasigroup.hom ↔ IsHomCycleSet B HomLeftQuasigroup.hom :=
  ⟨isHomCycleSet_mp e, isHomCycleSet_mp e.symm⟩

/-- Canonical `HomCycleSet` associated to a `YangBaxter.CycleSet` with `hom = id`. -/
@[expose, instance_reducible] def HomCycleSet.ofCycleSet (X : Type*) [CycleSet X] :
    HomCycleSet X where
  toLeftQuasigroup := CycleSet.toLeftQuasigroup X; hom := id; hom_mul _ _ := rfl
  hom_cycle_eq₁ := CycleSet.cycle_eq; hom_cycle_eq₂ := CycleSet.cycle_eq
  hom_cycle_eq₃ := CycleSet.cycle_eq
@[simp] lemma HomCycleSet.ofCycleSet_mul (X : Type*) [CycleSet X] (x y : X) :
    @HMul.hMul X X X (@instHMul X (ofCycleSet X).toLeftQuasigroup.toMul) x y =
      CycleSet.sigma x y := rfl
@[simp] lemma HomCycleSet.ofCycleSet_hom (X : Type*) [CycleSet X] (x : X) :
    @HomLeftQuasigroup.hom X (ofCycleSet X).toHomLeftQuasigroup x = x := rfl

private lemma perm_c_iff_eq {X : Type*} (e : X → Equiv.Perm X) (α : X → X) (a b c d : X → X → X) :
    (∀ x y : X, α ∘ e (a x y) ∘ e (b x y) = e (c x y) ∘ e (d x y) ∘ α) ↔
      (∀ x y z : X, α ((e (b x y)).symm ((e (a x y)).symm z)) =
        (e (d x y)).symm ((e (c x y)).symm (α z))) := by
  refine ⟨fun h x y z ↦ ?_, fun h x y ↦ funext fun w ↦ ?_⟩
  · have hw := congr_fun (h x y) ((e (b x y)).symm ((e (a x y)).symm z))
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at hw
    rw [hw, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  · let z := e (a x y) (e (b x y) w)
    have hw : (e (b x y)).symm ((e (a x y)).symm z) = w := by simp only [z, Equiv.symm_apply_apply]
    have hz := h x y z; rw [hw] at hz
    simpa only [Function.comp_apply, Equiv.apply_symm_apply, z] using
      (congr_arg (e (c x y) ∘ e (d x y)) hz).symm

/-- A left Hom-quasigroup `(Q, *, hom)` is a Hom-cycle set iff `(LeftQuasigroup.toQuad Q, hom)`
is a left non-degenerate involutive HYBE solution. -/
theorem HomLeftQuasigroup.isLNDIHYBESolution_toQuad_iff_isHomCycleSet
    (Q : Type*) [HomLeftQuasigroup Q] :
    IsLNDIHYBESolution (LeftQuasigroup.toQuad Q) hom ↔ IsHomCycleSet Q hom := by
  have hbij := LeftQuasigroup.isLeftNondegenerate_toQuad Q
  have h6 := isLNDIHYBESolution_iff_six_of_bijective hom hbij
  dsimp only at h6; rw [h6]
  let e : Q → Equiv.Perm Q := fun u ↦ Equiv.ofBijective _ (hbij u)
  have hop : ∀ u v : Q, (e u).symm v = u * v :=
    fun u v ↦ LeftQuasigroup.leftPerm_toQuad_symm_apply Q u v
  have he : ∀ u : Q, (e u : Q → Q) = ybeLeft (LeftQuasigroup.toQuad Q) u := fun _ ↦ rfl
  have hinv : ∀ x y : Q, ybeRight (LeftQuasigroup.toQuad Q) y x =
      (e (ybeLeft (LeftQuasigroup.toQuad Q) x y)).symm x := fun x y ↦ by
    change LeftQuasigroup.ldiv x y * x = (e (LeftQuasigroup.ldiv x y)).symm x; rw [hop]
  have hLα : ∀ x : Q, hom ∘ ybeLeft (LeftQuasigroup.toQuad Q) x =
      ybeLeft (LeftQuasigroup.toQuad Q) (hom x) ∘ hom := fun x ↦ funext fun y ↦ by
    simp only [Function.comp_apply, ybeLeft_apply, LeftQuasigroup.toQuad_apply, hom_ldiv]
  have hc1 := perm_c_iff_eq e hom (fun x _ ↦ hom x) (fun x y ↦ (e x).symm y)
    (fun _ y ↦ hom y) (fun x y ↦ (e y).symm x)
  have hc2 := perm_c_iff_eq e hom (fun x _ ↦ x) (fun x y ↦ (e (hom x)).symm y)
    (fun _ y ↦ hom y) (fun x y ↦ (e y).symm (hom x))
  have hc3 := perm_c_iff_eq e hom (fun x _ ↦ x) (fun x y ↦ (e (hom x)).symm (hom y))
    (fun _ y ↦ y) (fun x y ↦ (e (hom y)).symm (hom x))
  simp only [he] at hc1 hc2 hc3; rw [hc1, hc2, hc3]; simp only [hop]; rw [isHomCycleSet_iff]
  exact ⟨fun ⟨_, _, h⟩ ↦ ⟨hom_mul, h⟩, fun ⟨_, h⟩ ↦ ⟨hinv, hLα, h⟩⟩

/-- For every Hom-cycle set `(Q, *, hom)`, `(LeftQuasigroup.toQuad Q, hom)` is a left
non-degenerate involutive HYBE solution. -/
theorem HomCycleSet.isLNDIHYBESolution_toQuad (Q : Type*) [HomCycleSet Q] :
    IsLNDIHYBESolution (LeftQuasigroup.toQuad Q) HomLeftQuasigroup.hom :=
  (HomLeftQuasigroup.isLNDIHYBESolution_toQuad_iff_isHomCycleSet Q).mpr (isHomCycleSet Q)

/-- Theorem characterizing `IsLNDIHYBESolution` as `IsHomCycleSet` on `toHomLeftQuasigroup`. -/
theorem IsLNDIHYBESolution.isHomCycleSet_toHomLeftQuasigroup
    {X : Type*} {r : X × X → X × X} {α : X → X} (h : IsLNDIHYBESolution r α) :
    @IsHomCycleSet X (toHomLeftQuasigroup h.1 h.2.2.1).toLeftQuasigroup α := by
  let hL : IsLeftNondegenerate r := h.1
  let hq : HomLeftQuasigroup X := toHomLeftQuasigroup hL h.2.2.1
  have hsol : IsLNDIHYBESolution (@LeftQuasigroup.toQuad X hq.toLeftQuasigroup) α := by
    rwa [toQuad_toHomLeftQuasigroup hL h.2.1 h.2.2.1]
  exact (@HomLeftQuasigroup.isLNDIHYBESolution_toQuad_iff_isHomCycleSet X hq).mp hsol

/-- Hom-cycle set structure on `(X, α)` associated to a left non-degenerate involutive HYBE
solution `(X, r, α)`, with $x \cdot y = \lambda_x^{-1}(y)$ and endomorphism $\alpha$. -/
@[expose, instance_reducible] noncomputable def IsLNDIHYBESolution.toHomCycleSet
    {X : Type*} {r : X × X → X × X} {α : X → X} (h : IsLNDIHYBESolution r α) : HomCycleSet X where
  toHomLeftQuasigroup := toHomLeftQuasigroup h.1 h.2.2.1
  hom_cycle_eq₁ := h.isHomCycleSet_toHomLeftQuasigroup.2.1
  hom_cycle_eq₂ := h.isHomCycleSet_toHomLeftQuasigroup.2.2.1
  hom_cycle_eq₃ := h.isHomCycleSet_toHomLeftQuasigroup.2.2.2

section ToHomCycleSetAPI
variable {X : Type*} {r : X × X → X × X} {α : X → X} (h : IsLNDIHYBESolution r α)
lemma IsLNDIHYBESolution.toHomCycleSet_toHomLeftQuasigroup :
    h.toHomCycleSet.toHomLeftQuasigroup = toHomLeftQuasigroup h.1 h.2.2.1 := rfl
@[simp] lemma IsLNDIHYBESolution.toHomCycleSet_mul (x y : X) :
    @HMul.hMul X X X (@instHMul X h.toHomCycleSet.toLeftQuasigroup.toMul) x y =
      (IsLeftNondegenerate.leftPerm h.1 x).symm y := rfl
@[simp] lemma IsLNDIHYBESolution.toHomCycleSet_ldiv (x y : X) :
    @LeftQuasigroup.ldiv X h.toHomCycleSet.toLeftQuasigroup x y = (r (x, y)).1 := rfl
@[simp] lemma IsLNDIHYBESolution.toHomCycleSet_hom (x : X) :
    @HomLeftQuasigroup.hom X h.toHomCycleSet.toHomLeftQuasigroup x = α x := rfl
/-- Recovering `(r, α)` from `h.toHomCycleSet`. -/
theorem IsLNDIHYBESolution.toQuad_toHomCycleSet :
    @LeftQuasigroup.toQuad X h.toHomCycleSet.toLeftQuasigroup = r :=
  IsLeftNondegenerate.toQuad_toLeftQuasigroup h.1 h.2.1
end ToHomCycleSetAPI

/-- Recovering a Hom-cycle set from `(LeftQuasigroup.toQuad Q, hom)`. -/
@[simp] theorem HomCycleSet.toHomCycleSet_toQuad (Q : Type*) [inst : HomCycleSet Q] :
    (isLNDIHYBESolution_toQuad Q).toHomCycleSet = inst :=
  ext (fun x y ↦ LeftQuasigroup.leftPerm_toQuad_symm_apply Q x y) fun _ ↦ rfl

/-! ### Section 2: Categories `HomCycleSetCat` ($\mathsf{HCS}$) and `LNDIHomBraidCat` -/

section CategoriesHCSSHYBE
open CategoryTheory
universe u

/-- Bundled object for a Hom-cycle set ($\mathsf{HCS}$). -/
structure HomCycleSetCat : Type (u + 1) where
  /-- Carrier type. -/ carrier : Type u
  /-- Hom-cycle set structure. -/ [str : HomCycleSet carrier]
scoped[Papers.arxiv_2212_00274] attribute [instance] HomCycleSetCat.str

namespace HomCycleSetCat
/-- Morphisms in `HomCycleSetCat` are `HomLeftQuasigroupHom`. -/
@[ext] structure Hom (A B : HomCycleSetCat.{u}) : Type u where
  /-- Underlying `HomLeftQuasigroupHom`. -/
  hom : @HomLeftQuasigroupHom A.carrier B.carrier A.str.toHomLeftQuasigroup
    B.str.toHomLeftQuasigroup
lemma Hom.ext_apply {A B : HomCycleSetCat.{u}} {f g : Hom A B}
    (h : ∀ x : A.carrier, f.hom.toFun x = g.hom.toFun x) : f = g := by
  cases f; cases g; congr; exact HomLeftQuasigroupHom.ext h
/-- Category structure on `HomCycleSetCat`. -/
instance instCategory : Category.{u} HomCycleSetCat.{u} where
  Hom := Hom
  id A := ⟨@HomLeftQuasigroupHom.id A.carrier A.str.toHomLeftQuasigroup⟩
  comp {A B C} f g := ⟨@HomLeftQuasigroupHom.comp A.carrier B.carrier C.carrier
    A.str.toHomLeftQuasigroup B.str.toHomLeftQuasigroup C.str.toHomLeftQuasigroup g.hom f.hom⟩
  id_comp _ := Hom.ext_apply fun _ ↦ rfl; comp_id _ := Hom.ext_apply fun _ ↦ rfl
  assoc _ _ _ := Hom.ext_apply fun _ ↦ rfl
lemma comp_toFun {A B C : HomCycleSetCat.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).hom.toFun = g.hom.toFun ∘ f.hom.toFun := rfl
private lemma eqToHom_toFun {A B : HomCycleSetCat.{u}} (h : A = B) (x : A.carrier) :
    (eqToHom h).hom.toFun x = cast (congr_arg carrier h) x := by subst h; rfl
end HomCycleSetCat

/-- Full subcategory inclusion $\mathsf{HCS} \hookrightarrow \mathsf{HQG}$. -/
@[expose] def homCycleSetToHomLeftQuasigroup :
    HomCycleSetCat.{u} ⥤ HomLeftQuasigroupCat.{u} where
  obj C := @HomLeftQuasigroupCat.mk C.carrier C.str.toHomLeftQuasigroup
  map f := ⟨f.hom⟩
  map_id _ := HomLeftQuasigroupCat.Hom.ext_apply fun _ ↦ rfl
  map_comp _ _ := HomLeftQuasigroupCat.Hom.ext_apply fun _ ↦ rfl
/-- `homCycleSetToHomLeftQuasigroup` is full. -/
instance instFullHomCycleSetToHomLeftQuasigroup :
    homCycleSetToHomLeftQuasigroup.{u}.Full where
  map_surjective f := ⟨⟨f.hom⟩, HomLeftQuasigroupCat.Hom.ext_apply fun _ ↦ rfl⟩
/-- `homCycleSetToHomLeftQuasigroup` is faithful. -/
instance instFaithfulHomCycleSetToHomLeftQuasigroup :
    homCycleSetToHomLeftQuasigroup.{u}.Faithful where
  map_injective h := HomCycleSetCat.Hom.ext_apply fun x ↦
    DFunLike.congr_fun (congr_arg HomLeftQuasigroupCat.Hom.hom h) x

/-- Full subcategory inclusion $\mathsf{CS} \hookrightarrow \mathsf{HCS}$. -/
@[expose] def cycleSetToHomCycleSet : CycleSetCat.{u} ⥤ HomCycleSetCat.{u} where
  obj C := @HomCycleSetCat.mk C.carrier (HomCycleSet.ofCycleSet C.carrier)
  map {C₁ C₂} f := ⟨@HomLeftQuasigroupHom.mk C₁.carrier C₂.carrier
    (HomCycleSet.ofCycleSet C₁.carrier).toHomLeftQuasigroup
    (HomCycleSet.ofCycleSet C₂.carrier).toHomLeftQuasigroup
    (@MulHom.mk C₁.carrier C₂.carrier
      (HomCycleSet.ofCycleSet C₁.carrier).toLeftQuasigroup.toMul
      (HomCycleSet.ofCycleSet C₂.carrier).toLeftQuasigroup.toMul f.hom.toFun f.hom.map_sigma)
    fun _ ↦ rfl⟩
  map_id _ := HomCycleSetCat.Hom.ext_apply fun _ ↦ rfl
  map_comp _ _ := HomCycleSetCat.Hom.ext_apply fun _ ↦ rfl
/-- `cycleSetToHomCycleSet` is full. -/
instance instFullCycleSetToHomCycleSet : cycleSetToHomCycleSet.{u}.Full where
  map_surjective {C₁ C₂} f :=
    ⟨⟨@CycleSetHom.mk C₁.carrier C₂.carrier C₁.str C₂.str f.hom.toFun f.hom.map_mul'⟩,
      HomCycleSetCat.Hom.ext_apply fun _ ↦ rfl⟩
/-- `cycleSetToHomCycleSet` is faithful. -/
instance instFaithfulCycleSetToHomCycleSet : cycleSetToHomCycleSet.{u}.Faithful where
  map_injective h := CycleSetCat.Hom.ext_apply fun x ↦
    DFunLike.congr_fun (congr_arg HomCycleSetCat.Hom.hom h) x

/-- Bundled object for a left non-degenerate involutive HYBE solution
($\mathsf{S}_{\mathrm{hybe}}$). -/
structure LNDIHomBraidCat : Type (u + 1) where
  /-- Carrier type. -/ carrier : Type u
  /-- Braid map. -/ sol : carrier × carrier → carrier × carrier
  /-- Endomorphism. -/ hom : carrier → carrier
  /-- Left non-degeneracy. -/ isLeftNondegenerate : IsLeftNondegenerate sol
  /-- Involutivity. -/ involutive : Function.Involutive sol
  /-- HYBE compatibility. -/ isHYBE : IsHYBESolution sol hom

namespace LNDIHomBraidCat
/-- Morphisms in `LNDIHomBraidCat` are `IsHomQuadraticHom`. -/
@[ext] structure Hom (A B : LNDIHomBraidCat.{u}) : Type u where
  /-- Underlying function. -/ toFun : A.carrier → B.carrier
  /-- Compatibility. -/ isHomQuadraticHom' : IsHomQuadraticHom A.sol A.hom B.sol B.hom toFun
/-- Category structure on `LNDIHomBraidCat`. -/
instance instCategory : Category.{u} LNDIHomBraidCat.{u} where
  Hom := Hom; id A := ⟨id, isHomQuadraticHom_id A.sol A.hom⟩
  comp f g := ⟨g.toFun ∘ f.toFun, g.isHomQuadraticHom'.comp f.isHomQuadraticHom'⟩
  id_comp _ := Hom.ext rfl; comp_id _ := Hom.ext rfl; assoc _ _ _ := Hom.ext rfl
@[simp, grind =] lemma comp_toFun {A B C : LNDIHomBraidCat.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).toFun = g.toFun ∘ f.toFun := rfl
private lemma eqToHom_toFun {A B : LNDIHomBraidCat.{u}} (h : A = B) (x : A.carrier) :
    (eqToHom h).toFun x = cast (congr_arg carrier h) x := by subst h; rfl
private lemma mk_eq_mk {X : Type u} {r₁ r₂ : X × X → X × X} {α₁ α₂ : X → X}
    {hL₁ : IsLeftNondegenerate r₁} {hI₁ : Function.Involutive r₁} {hY₁ : IsHYBESolution r₁ α₁}
    {hL₂ : IsLeftNondegenerate r₂} {hI₂ : Function.Involutive r₂} {hY₂ : IsHYBESolution r₂ α₂}
    (hr : r₁ = r₂) (hα : α₁ = α₂) :
    mk X r₁ α₁ hL₁ hI₁ hY₁ = mk X r₂ α₂ hL₂ hI₂ hY₂ := by subst hr; subst hα; rfl
end LNDIHomBraidCat

/-- Full subcategory inclusion $\mathsf{S}_{\mathrm{hybe}} \hookrightarrow \mathsf{HQS}$. -/
@[expose] def lndiHomBraidToLNDIHomQuad : LNDIHomBraidCat.{u} ⥤ LNDIHomQuadCat.{u} where
  obj A := ⟨A.carrier, A.sol, A.hom, A.isLeftNondegenerate, A.involutive, A.isHYBE.1⟩
  map f := ⟨f.toFun, f.isHomQuadraticHom'⟩
  map_id _ := LNDIHomQuadCat.Hom.ext rfl; map_comp _ _ := LNDIHomQuadCat.Hom.ext rfl
/-- `lndiHomBraidToLNDIHomQuad` is full. -/
instance instFullLNDIHomBraidToLNDIHomQuad : lndiHomBraidToLNDIHomQuad.{u}.Full where
  map_surjective f := ⟨⟨f.toFun, f.isHomQuadraticHom'⟩, LNDIHomQuadCat.Hom.ext rfl⟩
/-- `lndiHomBraidToLNDIHomQuad` is faithful. -/
instance instFaithfulLNDIHomBraidToLNDIHomQuad : lndiHomBraidToLNDIHomQuad.{u}.Faithful where
  map_injective h := LNDIHomBraidCat.Hom.ext (congr_arg LNDIHomQuadCat.Hom.toFun h)

/-- Full subcategory inclusion $\mathsf{S}_{\mathrm{ybe}} \hookrightarrow
\mathsf{S}_{\mathrm{hybe}}$. -/
@[expose] def lndiBraidToLNDIHomBraid : LNDIBraidCat.{u} ⥤ LNDIHomBraidCat.{u} where
  obj A := ⟨A.carrier, A.sol, id, A.isLeftNondegenerate, A.involutive,
    (isHYBESolution_id_right_iff A.sol).mpr A.isYBE⟩
  map f := ⟨f.toFun, (isHomQuadraticHom_id_id_iff _ _ _).mpr f.isSolHom'⟩
  map_id _ := LNDIHomBraidCat.Hom.ext rfl; map_comp _ _ := LNDIHomBraidCat.Hom.ext rfl
/-- `lndiBraidToLNDIHomBraid` is full. -/
instance instFullLNDIBraidToLNDIHomBraid : lndiBraidToLNDIHomBraid.{u}.Full where
  map_surjective f :=
    ⟨⟨f.toFun, (isHomQuadraticHom_id_id_iff _ _ _).mp f.isHomQuadraticHom'⟩,
      LNDIHomBraidCat.Hom.ext rfl⟩
/-- `lndiBraidToLNDIHomBraid` is faithful. -/
instance instFaithfulLNDIBraidToLNDIHomBraid : lndiBraidToLNDIHomBraid.{u}.Faithful where
  map_injective h := LNDIBraidCat.Hom.ext (congr_arg LNDIHomBraidCat.Hom.toFun h)

/-- Functor $G : \mathsf{S}_{\mathrm{hybe}} \to \mathsf{HCS}$. -/
@[expose] noncomputable def lndiHomBraidToHomCycleSet :
    LNDIHomBraidCat.{u} ⥤ HomCycleSetCat.{u} where
  obj A := @HomCycleSetCat.mk A.carrier
    ((isLNDIHYBESolution_iff_isLeftNondegenerate A.sol A.hom).mpr
      ⟨A.isLeftNondegenerate, A.involutive, A.isHYBE⟩).toHomCycleSet
  map {A B} f := ⟨(homQuadraticHomEquivHomLeftQuasigroupHom
    A.isLeftNondegenerate A.involutive A.isHYBE.1
    B.isLeftNondegenerate B.involutive B.isHYBE.1)
    ⟨f.toFun, f.isHomQuadraticHom'⟩⟩
  map_id _ := HomCycleSetCat.Hom.ext_apply fun _ ↦ rfl
  map_comp _ _ := HomCycleSetCat.Hom.ext_apply fun _ ↦ rfl

/-- Functor $S : \mathsf{HCS} \to \mathsf{S}_{\mathrm{hybe}}$. -/
@[expose] def homCycleSetToLNDIHomBraid : HomCycleSetCat.{u} ⥤ LNDIHomBraidCat.{u} where
  obj C := ⟨C.carrier, LeftQuasigroup.toQuad C.carrier, HomLeftQuasigroup.hom,
    LeftQuasigroup.isLeftNondegenerate_toQuad C.carrier, LeftQuasigroup.involutive_toQuad C.carrier,
    (HomCycleSet.isLNDIHYBESolution_toQuad C.carrier).2.2⟩
  map f := ⟨f.hom.toFun, (HomLeftQuasigroup.isHomQuadraticHom_toQuad_iff f.hom.toFun).mpr
    ⟨f.hom.map_mul', funext f.hom.map_hom'⟩⟩
  map_id _ := LNDIHomBraidCat.Hom.ext rfl; map_comp _ _ := LNDIHomBraidCat.Hom.ext rfl

/-- Strict composition identity $S \circ G = \mathrm{Id}_{\mathsf{S}_{\mathrm{hybe}}}$. -/
theorem lndiHomBraidToHomCycleSet_comp_homCycleSetToLNDIHomBraid :
    lndiHomBraidToHomCycleSet.{u} ⋙ homCycleSetToLNDIHomBraid.{u} = 𝟭 LNDIHomBraidCat.{u} :=
  CategoryTheory.Functor.ext
    (fun ⟨_, _, _, hL, hI, _⟩ ↦ LNDIHomBraidCat.mk_eq_mk (hL.toQuad_toLeftQuasigroup hI) rfl)
    fun _ _ _ ↦ LNDIHomBraidCat.Hom.ext <| funext fun _ ↦ by
      simp only [LNDIHomBraidCat.comp_toFun, Function.comp_apply, LNDIHomBraidCat.eqToHom_toFun,
        Functor.id_map]; rfl

/-- Strict composition identity $G \circ S = \mathrm{Id}_{\mathsf{HCS}}$. -/
theorem homCycleSetToLNDIHomBraid_comp_lndiHomBraidToHomCycleSet :
    homCycleSetToLNDIHomBraid.{u} ⋙ lndiHomBraidToHomCycleSet.{u} = 𝟭 HomCycleSetCat.{u} :=
  CategoryTheory.Functor.ext
    (fun C ↦ by cases C with | @mk X inst =>
      exact congr_arg (@HomCycleSetCat.mk X) (@HomCycleSet.toHomCycleSet_toQuad X inst))
    fun _ _ _ ↦ HomCycleSetCat.Hom.ext_apply fun _ ↦ by
      simp only [HomCycleSetCat.comp_toFun, Function.comp_apply, HomCycleSetCat.eqToHom_toFun,
        Functor.id_map]; rfl

/-- Categorical equivalence (isomorphism) $\mathsf{S}_{\mathrm{hybe}} \simeq \mathsf{HCS}$
(Theorem 4.2, `\label{thlndihcs}`). -/
@[expose] noncomputable def lndiHomBraidEquivHomCycleSet :
    LNDIHomBraidCat.{u} ≌ HomCycleSetCat.{u} :=
  CategoryTheory.Equivalence.mk lndiHomBraidToHomCycleSet homCycleSetToLNDIHomBraid
    (eqToIso lndiHomBraidToHomCycleSet_comp_homCycleSetToLNDIHomBraid.symm)
    (eqToIso homCycleSetToLNDIHomBraid_comp_lndiHomBraidToHomCycleSet)

/-- Compatibility of $G$ with $\mathsf{S}_{\mathrm{hybe}} \hookrightarrow \mathsf{HQS}$ and
$\mathsf{HCS} \hookrightarrow \mathsf{HQG}$. -/
theorem lndiHomBraidToHomCycleSet_comp_homCycleSetToHomLeftQuasigroup :
    lndiHomBraidToHomCycleSet.{u} ⋙ homCycleSetToHomLeftQuasigroup.{u} =
      lndiHomBraidToLNDIHomQuad.{u} ⋙ lndiHomQuadToHomLeftQuasigroup.{u} :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl)
    fun _ _ _ ↦ HomLeftQuasigroupCat.Hom.ext_apply fun _ ↦ rfl

/-- Compatibility of $S$ with $\mathsf{HCS} \hookrightarrow \mathsf{HQG}$ and
$\mathsf{S}_{\mathrm{hybe}} \hookrightarrow \mathsf{HQS}$. -/
theorem homCycleSetToLNDIHomBraid_comp_lndiHomBraidToLNDIHomQuad :
    homCycleSetToLNDIHomBraid.{u} ⋙ lndiHomBraidToLNDIHomQuad.{u} =
      homCycleSetToHomLeftQuasigroup.{u} ⋙ homLeftQuasigroupToLNDIHomQuad.{u} :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ LNDIHomQuadCat.Hom.ext rfl

/-- Compatibility of $G$ with $\mathsf{S}_{\mathrm{ybe}} \hookrightarrow
\mathsf{S}_{\mathrm{hybe}}$ and $\mathsf{CS} \hookrightarrow \mathsf{HCS}$. -/
theorem lndiBraidToCycleSet_comp_cycleSetToHomCycleSet :
    lndiBraidToCycleSet.{u} ⋙ cycleSetToHomCycleSet.{u} =
      lndiBraidToLNDIHomBraid.{u} ⋙ lndiHomBraidToHomCycleSet.{u} :=
  CategoryTheory.Functor.ext
    (fun A ↦ congr_arg (@HomCycleSetCat.mk A.carrier)
      (HomCycleSet.ext (fun _ _ ↦ rfl) (fun _ ↦ rfl)))
    fun _ _ _ ↦ HomCycleSetCat.Hom.ext_apply fun _ ↦ by
      simp only [Functor.comp_map, HomCycleSetCat.comp_toFun, Function.comp_apply,
        HomCycleSetCat.eqToHom_toFun]; rfl

/-- Compatibility of $S$ with $\mathsf{CS} \hookrightarrow \mathsf{HCS}$ and
$\mathsf{S}_{\mathrm{ybe}} \hookrightarrow \mathsf{S}_{\mathrm{hybe}}$. -/
theorem cycleSetToLNDIBraid_comp_lndiBraidToLNDIHomBraid :
    cycleSetToLNDIBraid.{u} ⋙ lndiBraidToLNDIHomBraid.{u} =
      cycleSetToHomCycleSet.{u} ⋙ homCycleSetToLNDIHomBraid.{u} :=
  CategoryTheory.Functor.ext
    (fun _ ↦ LNDIHomBraidCat.mk_eq_mk (funext fun ⟨_, _⟩ ↦ rfl) rfl)
    fun _ _ _ ↦ LNDIHomBraidCat.Hom.ext <| funext fun _ ↦ by
      simp only [Functor.comp_map, LNDIHomBraidCat.comp_toFun, Function.comp_apply,
        LNDIHomBraidCat.eqToHom_toFun]; rfl
end CategoriesHCSSHYBE

/-! ### Section 3: Characterizations, Concrete Families, and Equivalent Equations -/

namespace HomLeftQuasigroup
section Characterizations
variable {Q : Type*} [HomLeftQuasigroup Q]

private lemma d4_iff_sq_mul_hom :
    (∀ x : Q, ybeLeft (LeftQuasigroup.toQuad Q) x ∘ hom =
      hom ∘ ybeLeft (LeftQuasigroup.toQuad Q) (hom x)) ↔
      (∀ x y : Q, hom (hom x) * hom y = x * hom y) := by
  refine ⟨fun h x y ↦ ?_, fun h x ↦ funext fun y ↦ ?_⟩
  · have hy := congr_fun (h x) (hom x * y)
    simp only [Function.comp_apply, ybeLeft_apply, LeftQuasigroup.toQuad_apply,
      LeftQuasigroup.ldiv_mul_cancel] at hy
    have hxy := LeftQuasigroup.ldiv_eq_iff.mp hy; rw [hom_mul] at hxy; exact hxy.symm
  · simp only [Function.comp_apply, ybeLeft_apply, LeftQuasigroup.toQuad_apply]
    exact LeftQuasigroup.ldiv_eq_iff.mpr <| by
      rw [← h x (LeftQuasigroup.ldiv (hom x) y), ← hom_mul, LeftQuasigroup.mul_ldiv_cancel]

private lemma d5_iff_hom_cycle_eq₂ :
    let e : Q → Equiv.Perm Q := fun u ↦ Equiv.ofBijective _
      (LeftQuasigroup.isLeftNondegenerate_toQuad Q u)
    (∀ x y : Q, hom ∘ ybeLeft (LeftQuasigroup.toQuad Q) x ∘
        ybeLeft (LeftQuasigroup.toQuad Q) ((e (hom x)).symm y) =
      ybeLeft (LeftQuasigroup.toQuad Q) (hom y) ∘
        ybeLeft (LeftQuasigroup.toQuad Q) ((e y).symm (hom x)) ∘ hom) ↔
      (∀ x y z : Q, hom ((hom x * y) * (x * z)) = (y * hom x) * (hom y * hom z)) := by
  intro e
  have heq := perm_c_iff_eq e hom (fun x _ ↦ x) (fun x y ↦ (e (hom x)).symm y)
    (fun _ y ↦ hom y) (fun x y ↦ (e y).symm (hom x))
  have hop : ∀ u v : Q, (e u).symm v = u * v :=
    fun u v ↦ LeftQuasigroup.leftPerm_toQuad_symm_apply Q u v
  have he_coe : ∀ u : Q, (e u : Q → Q) = ybeLeft (LeftQuasigroup.toQuad Q) u := fun _ ↦ rfl
  simpa only [he_coe, ybeLeft_def, LeftQuasigroup.toQuad_apply, hop] using heq

/-- Two-equation characterization of Hom-cycle sets (Theorem 4.3, `\label{thhcs2}`):
`(Q, *, hom)` is a Hom-cycle set iff $\alpha^2(x)\alpha(y) = x\alpha(y)$ and
$(x\alpha(y))(\alpha(x)\alpha(z)) = (y\alpha(x))(\alpha(y)\alpha(z))$ for all $x, y, z$. -/
theorem isHomCycleSet_iff_sq_comm :
    IsHomCycleSet Q hom ↔ (∀ x y : Q, hom (hom x) * hom y = x * hom y) ∧
      (∀ x y z : Q, (x * hom y) * (hom x * hom z) = (y * hom x) * (hom y * hom z)) := by
  rw [← isLNDIHYBESolution_toQuad_iff_isHomCycleSet]
  have hbij := LeftQuasigroup.isLeftNondegenerate_toQuad Q
  have h5 := isLNDIHYBESolution_iff_five_of_bijective hom hbij
  dsimp only at h5; rw [h5]
  have hinv : ∀ x y : Q, ybeRight (LeftQuasigroup.toQuad Q) y x =
      (Equiv.ofBijective _ (hbij (ybeLeft (LeftQuasigroup.toQuad Q) x y))).symm x :=
    fun x y ↦ by
      change LeftQuasigroup.ldiv x y * x =
        ((LeftQuasigroup.isLeftNondegenerate_toQuad Q).leftPerm
          (LeftQuasigroup.ldiv x y)).symm x
      rw [LeftQuasigroup.leftPerm_toQuad_symm_apply]
  have hLα : ∀ x : Q, hom ∘ ybeLeft (LeftQuasigroup.toQuad Q) x =
      ybeLeft (LeftQuasigroup.toQuad Q) (hom x) ∘ hom := fun x ↦ funext fun y ↦ by
    simp only [Function.comp_apply, ybeLeft_apply, LeftQuasigroup.toQuad_apply, hom_ldiv]
  have hd5 := d5_iff_hom_cycle_eq₂ (Q := Q); dsimp only at hd5
  rw [d4_iff_sq_mul_hom, hd5]
  refine ⟨fun ⟨_, _, h1, h2⟩ ↦ ⟨h1, fun x y z ↦ ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨hinv, hLα, h1, fun x y z ↦ ?_⟩⟩
  · have he := h2 x y z; rw [hom_mul, hom_mul, hom_mul, h1 x y] at he; exact he
  · rw [hom_mul, hom_mul, hom_mul, h1 x y]; exact h2 x y z

/-- If $\alpha^2(x)\alpha(y) = x\alpha(y)$ for all $x, y$, then
$(x \cdot \alpha^2(y)) \cdot \alpha(z) = (x \cdot y) \cdot \alpha(z)$ for all $x, y, z$
(Lemma 4.8, `\eqref{eqderives}`). -/
theorem mul_hom_sq_mul_hom_eq (h : ∀ x y : Q, hom (hom x) * hom y = x * hom y) (x y z : Q) :
    (x * hom (hom y)) * hom z = (x * y) * hom z := by
  rw [← h (x * y) z, hom_mul, hom_mul, h x (hom y)]
/-- Given $\alpha^2(x)\alpha(y) = x\alpha(y)$ in a left Hom-quasigroup, the three Hom-cycle
equations are mutually equivalent (Lemma 4.9, `\label{Lemevquival}`). -/
theorem hom_cycle_eqs_tfae (h : ∀ x y : Q, hom (hom x) * hom y = x * hom y) :
    [∀ x y z : Q, hom ((x * y) * (hom x * z)) = (y * x) * (hom y * hom z),
      ∀ x y z : Q, hom ((hom x * y) * (x * z)) = (y * hom x) * (hom y * hom z),
      ∀ x y z : Q, hom ((hom x * hom y) * (x * z)) = (hom y * hom x) * (y * hom z)].TFAE := by
  tfae_have 1 → 2 := fun h1 x y z ↦ by
    have h1' := h1 (hom x) y z; simp only [hom_mul] at h1' ⊢; rwa [h (hom x) z] at h1'
  tfae_have 2 → 3 := fun h2 x y z ↦ by have h2' := h2 x (hom y) z; rwa [h y z] at h2'
  tfae_have 3 → 1 := fun h3 x y z ↦ by
    have h3' := h3 (hom x) (hom y) z
    have hL : hom ((hom (hom x) * hom (hom y)) * (hom x * z)) = hom ((x * y) * (hom x * z)) := by
      rw [← hom_mul (hom x) (hom y), ← hom_mul x y, hom_mul, h (hom (x * y)) (hom x * z), ← hom_mul]
    have hR : (hom (hom y) * hom (hom x)) * (hom y * hom z) = (y * x) * (hom y * hom z) := by
      rw [h y (hom x), ← hom_mul y z, mul_hom_sq_mul_hom_eq h y x (y * z), hom_mul y z]
    rwa [hL, hR] at h3'
  tfae_finish
/-- A left Hom-quasigroup is a Hom-cycle set iff $\alpha^2(x)\alpha(y) = x\alpha(y)$ and the first
Hom-cycle equation $\alpha((xy)(\alpha(x)z)) = (yx)(\alpha(y)\alpha(z))$ hold (Theorem 4.10). -/
theorem isHomCycleSet_iff_sq_and_eq₁ :
    IsHomCycleSet Q hom ↔ (∀ x y : Q, hom (hom x) * hom y = x * hom y) ∧
      (∀ x y z : Q, hom ((x * y) * (hom x * z)) = (y * x) * (hom y * hom z)) :=
  ⟨fun h ↦ ⟨(isHomCycleSet_iff_sq_comm.mp h).1, h.2.1⟩, fun ⟨hsq, h1⟩ ↦ ⟨hom_mul, h1,
    ((hom_cycle_eqs_tfae hsq).out 1 2).mp h1, ((hom_cycle_eqs_tfae hsq).out 1 3).mp h1⟩⟩
/-- A left Hom-quasigroup is a Hom-cycle set iff $\alpha^2(x)\alpha(y) = x\alpha(y)$ and the second
Hom-cycle equation $\alpha((\alpha(x)y)(xz)) = (y\alpha(x))(\alpha(y)\alpha(z))$ hold
(Theorem 4.10). -/
theorem isHomCycleSet_iff_sq_and_eq₂ :
    IsHomCycleSet Q hom ↔ (∀ x y : Q, hom (hom x) * hom y = x * hom y) ∧
      (∀ x y z : Q, hom ((hom x * y) * (x * z)) = (y * hom x) * (hom y * hom z)) :=
  ⟨fun h ↦ ⟨(isHomCycleSet_iff_sq_comm.mp h).1, h.2.2.1⟩, fun ⟨hsq, h2⟩ ↦ ⟨hom_mul,
    ((hom_cycle_eqs_tfae hsq).out 2 1).mp h2, h2, ((hom_cycle_eqs_tfae hsq).out 2 3).mp h2⟩⟩
/-- A left Hom-quasigroup is a Hom-cycle set iff $\alpha^2(x)\alpha(y) = x\alpha(y)$ and the third
Hom-cycle equation $\alpha((\alpha(x)\alpha(y))(xz)) = (\alpha(y)\alpha(x))(y\alpha(z))$ hold
(Theorem 4.10). -/
theorem isHomCycleSet_iff_sq_and_eq₃ :
    IsHomCycleSet Q hom ↔ (∀ x y : Q, hom (hom x) * hom y = x * hom y) ∧
      (∀ x y z : Q, hom ((hom x * hom y) * (x * z)) = (hom y * hom x) * (y * hom z)) :=
  ⟨fun h ↦ ⟨(isHomCycleSet_iff_sq_comm.mp h).1, h.2.2.2⟩, fun ⟨hsq, h3⟩ ↦ ⟨hom_mul,
    ((hom_cycle_eqs_tfae hsq).out 3 1).mp h3, ((hom_cycle_eqs_tfae hsq).out 3 2).mp h3, h3⟩⟩
/-- A left Hom-quasigroup is a Hom-cycle set iff $\alpha^2(x)\alpha(y) = x\alpha(y)$ and at
least one of the three Hom-cycle equations holds (Theorem 4.10). -/
theorem isHomCycleSet_iff_sq_and_or :
    IsHomCycleSet Q hom ↔ (∀ x y : Q, hom (hom x) * hom y = x * hom y) ∧
      ((∀ x y z : Q, hom ((x * y) * (hom x * z)) = (y * x) * (hom y * hom z)) ∨
        (∀ x y z : Q, hom ((hom x * y) * (x * z)) = (y * hom x) * (hom y * hom z)) ∨
        (∀ x y z : Q, hom ((hom x * hom y) * (x * z)) = (hom y * hom x) * (y * hom z))) :=
  ⟨fun h ↦ ⟨(isHomCycleSet_iff_sq_comm.mp h).1, Or.inl h.2.1⟩,
   fun ⟨hsq, h⟩ ↦ h.elim (fun h1 ↦ isHomCycleSet_iff_sq_and_eq₁.mpr ⟨hsq, h1⟩)
     fun h' ↦ h'.elim (fun h2 ↦ isHomCycleSet_iff_sq_and_eq₂.mpr ⟨hsq, h2⟩)
       (fun h3 ↦ isHomCycleSet_iff_sq_and_eq₃.mpr ⟨hsq, h3⟩)⟩
/-- Constant-endomorphism criterion (Example 4.5): if $\alpha(u) = \theta$ for all $u \in Q$, then
`(Q, *, hom)` is a Hom-cycle set iff $x \cdot \theta = \theta$ for all $x \in Q$. -/
theorem isHomCycleSet_of_const_iff {θ : Q} (hα : ∀ u : Q, hom u = θ) :
    IsHomCycleSet Q hom ↔ ∀ x : Q, x * θ = θ := by
  have hθ : θ * θ = θ := by
    calc θ * θ = hom θ * hom θ := by rw [hα θ]
      _ = hom (θ * θ) := (hom_mul θ θ).symm
      _ = θ := hα (θ * θ)
  rw [isHomCycleSet_iff_sq_comm]
  refine ⟨fun ⟨h1, _⟩ x ↦ ?_, fun hrz ↦ ⟨fun x y ↦ by simp only [hα, hrz],
    fun x y z ↦ by simp only [hα, hrz]⟩⟩
  have hx := h1 x θ; rw [hα, hα] at hx; exact hx.symm.trans hθ
/-- Constant-endomorphism HYBE correspondence on `(LeftQuasigroup.toQuad Q, hom)`
(Example 4.5). -/
theorem isLNDIHYBESolution_toQuad_of_const_iff {θ : Q} (hα : ∀ u : Q, hom u = θ) :
    IsLNDIHYBESolution (LeftQuasigroup.toQuad Q) hom ↔ ∀ x : Q, x * θ = θ :=
  (isLNDIHYBESolution_toQuad_iff_isHomCycleSet Q).trans (isHomCycleSet_of_const_iff hα)
end Characterizations
end HomLeftQuasigroup

namespace HomCycleSet
variable {Q : Type*} [HomCycleSet Q]
/-- First two-equation law $\alpha^2(x)\alpha(y) = x\alpha(y)$ in any Hom-cycle set. -/
theorem hom_sq_mul_hom (x y : Q) :
    HomLeftQuasigroup.hom (HomLeftQuasigroup.hom x) * HomLeftQuasigroup.hom y =
      x * HomLeftQuasigroup.hom y :=
  (HomLeftQuasigroup.isHomCycleSet_iff_sq_comm.mp (isHomCycleSet Q)).1 x y
/-- Second two-equation law $(x\alpha(y))(\alpha(x)\alpha(z)) = (y\alpha(x))(\alpha(y)\alpha(z))$
in any Hom-cycle set. -/
theorem hom_cycle_comm (x y z : Q) :
    (x * HomLeftQuasigroup.hom y) * (HomLeftQuasigroup.hom x * HomLeftQuasigroup.hom z) =
      (y * HomLeftQuasigroup.hom x) * (HomLeftQuasigroup.hom y * HomLeftQuasigroup.hom z) :=
  (HomLeftQuasigroup.isHomCycleSet_iff_sq_comm.mp (isHomCycleSet Q)).2 x y z
end HomCycleSet

/-- Unbundled two-equation characterization assuming `IsHomLeftQuasigroupMul op α`. -/
theorem isHomCycleSetMul_iff_sq_comm_of_isHomLeftQuasigroupMul
    {X : Type*} {op : X → X → X} {α : X → X} (h : IsHomLeftQuasigroupMul op α) :
    IsHomCycleSetMul op α ↔ (∀ x y : X, op (α (α x)) (α y) = op x (α y)) ∧
      (∀ x y z : X, op (op x (α y)) (op (α x) (α z)) = op (op y (α x)) (op (α y) (α z))) := by
  let inst : HomLeftQuasigroup X := HomLeftQuasigroup.ofIsHomLeftQuasigroupMul h
  have hiff := @HomLeftQuasigroup.isHomCycleSet_iff_sq_comm X inst
  rw [isHomCycleSet_iff, isHomLeftQuasigroup_iff] at hiff
  simp only [HomLeftQuasigroup.ofIsHomLeftQuasigroupMul_mul,
    HomLeftQuasigroup.ofIsHomLeftQuasigroupMul_hom] at hiff
  rw [isHomCycleSetMul_iff]
  exact ⟨fun ⟨_, hcs⟩ ↦ hiff.mp ⟨h.2, hcs⟩, fun hsq ↦ ⟨h, (hiff.mpr hsq).2⟩⟩

section Examples44To46
variable {X : Type*}
/-- Left-constant `op x y = f y` satisfies `IsHomCycleSetMul` iff `f` is bijective and commutes
with `α` (Example 4.4). -/
theorem isHomCycleSetMul_const_left_iff (f α : X → X) :
    IsHomCycleSetMul (fun _ y ↦ f y) α ↔ Function.Bijective f ∧ α ∘ f = f ∘ α := by
  constructor
  · intro h; by_cases hX : Nonempty X
    · obtain ⟨x₀⟩ := hX; exact ⟨h.1.1 x₀, funext fun y ↦ h.1.2 x₀ y⟩
    · have hE : IsEmpty X := not_nonempty_iff.mp hX
      exact ⟨⟨fun x ↦ isEmptyElim x, fun y ↦ isEmptyElim y⟩, funext fun y ↦ isEmptyElim y⟩
  · rintro ⟨hf, hcomm⟩
    have hpt : ∀ u : X, α (f u) = f (α u) := fun u ↦ congr_fun hcomm u
    refine ⟨⟨fun _ ↦ hf, fun _ y ↦ hpt y⟩,
      fun _ _ z ↦ by simp only [hpt], fun _ _ z ↦ by simp only [hpt],
      fun _ _ z ↦ by simp only [hpt]⟩
/-- Permutation family of Hom-cycle sets for a bijection `f : X → X` commuting with `α`
(Example 4.4). -/
theorem isHomCycleSetMul_const_left_of_bijective {f α : X → X}
    (hf : Function.Bijective f) (hcomm : α ∘ f = f ∘ α) : IsHomCycleSetMul (fun _ y ↦ f y) α :=
  (isHomCycleSetMul_const_left_iff f α).mpr ⟨hf, hcomm⟩
/-- Permutation family of Hom-cycle sets for `e : Equiv.Perm X` commuting with `α`
(Example 4.4). -/
theorem isHomCycleSetMul_const_left_perm {e : Equiv.Perm X} {α : X → X}
    (hcomm : α ∘ e = e ∘ α) : IsHomCycleSetMul (fun _ y ↦ e y) α :=
  isHomCycleSetMul_const_left_of_bijective e.bijective hcomm
/-- The quadratic map of `x * y = e y` is `permQuad e.symm e` (Example 4.4). -/
theorem toQuad_ofIsHomCycleSetMul_const_left_perm {e : Equiv.Perm X} {α : X → X}
    (hcomm : α ∘ e = e ∘ α) :
    @LeftQuasigroup.toQuad X
      (HomCycleSet.ofIsHomCycleSetMul (isHomCycleSetMul_const_left_perm hcomm)).toLeftQuasigroup =
      permQuad e.symm e := by
  funext ⟨x, y⟩
  have hldiv : ∀ u v : X,
      @LeftQuasigroup.ldiv X
        (HomCycleSet.ofIsHomCycleSetMul (isHomCycleSetMul_const_left_perm hcomm)).toLeftQuasigroup
        u v = e.symm v := fun u v ↦
    e.injective (by
      simpa only [HomCycleSet.ofIsHomCycleSetMul_mul, Equiv.apply_symm_apply] using
        @LeftQuasigroup.mul_ldiv_cancel X
          (HomCycleSet.ofIsHomCycleSetMul
            (isHomCycleSetMul_const_left_perm hcomm)).toLeftQuasigroup u v)
  simp only [LeftQuasigroup.toQuad_apply, hldiv, HomCycleSet.ofIsHomCycleSetMul_mul, permQuad_apply]
/-- Right-zero groupoids `(X, fun _ y ↦ y)` with any `α : X → X` satisfy `IsHomCycleSetMul`
(Example 4.6). -/
theorem isHomCycleSetMul_rightZero (α : X → X) : IsHomCycleSetMul (fun _ y : X ↦ y) α :=
  isHomCycleSetMul_const_left_of_bijective Function.bijective_id rfl
/-- Right-zero groupoids `(X, fun _ y ↦ y)` satisfy `IsDeltaBijectiveMul` (Example 4.6). -/
theorem isDeltaBijectiveMul_rightZero (X : Type*) : IsDeltaBijectiveMul (fun _ y : X ↦ y) := by
  rw [isDeltaBijectiveMul_iff]; exact Prod.swap_bijective
/-- The quadratic map of the right-zero Hom-cycle set `(X, fun _ y ↦ y, α)` is `Prod.swap`
(Example 4.6). -/
theorem toQuad_ofIsHomCycleSetMul_rightZero (α : X → X) :
    @LeftQuasigroup.toQuad X
      (HomCycleSet.ofIsHomCycleSetMul (isHomCycleSetMul_rightZero α)).toLeftQuasigroup =
      Prod.swap := by
  have h := toQuad_ofIsHomCycleSetMul_const_left_perm (e := Equiv.refl X) (α := α) rfl
  exact h.trans (funext fun ⟨x, y⟩ ↦ permQuad_apply (Equiv.refl X).symm (Equiv.refl X) x y)
/-- Conversely, the left quasigroup of `Prod.swap` has right-zero multiplication `x * y = y`
(Example 4.6). -/
theorem isLeftNondegenerate_swap_toLeftQuasigroup_mul (x y : X) :
    @HMul.hMul X X X (@instHMul X
      (IsLeftNondegenerate.toLeftQuasigroup (r := (Prod.swap : X × X → X × X))
        (fun a ↦ by rw [ybeLeft_swap a]; exact Function.bijective_id)).toMul) x y = y := by
  let hL : IsLeftNondegenerate (Prod.swap : X × X → X × X) :=
    fun a ↦ by rw [ybeLeft_swap a]; exact Function.bijective_id
  change (hL.leftPerm x).symm y = y; exact (Equiv.symm_apply_eq (hL.leftPerm x)).mpr rfl
end Examples44To46

end Papers.arxiv_2212_00274
