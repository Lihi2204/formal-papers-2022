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

public import Papers.arxiv_2212_00274.HomCycleSet

/-!
# Non-Degenerate Hom-Cycle Sets, Dual Hom-Cycle Sets, and Separation Witnesses

This module formalizes the non-degeneracy correspondence between $\Delta$-bijective Hom-cycle sets
and two-sided non-degenerate involutive HYBE solutions (Theorem 4.11, `\label{thdual}`), the
categories $\mathsf{ndHCS}$ (`NDHomCycleSetCat`) and $\mathsf{ndiS}_{\mathrm{hybe}}$
(`NDIHomBraidCat`), the categorical isomorphism $\mathsf{ndiS}_{\mathrm{hybe}} \simeq
\mathsf{ndHCS}$ (Corollary 4.12, `\label{CorNhcstoHybe}`), Bonatto's dual Hom-cycle set
`(Q, deltaDualOp Q, hom)` (Theorem 4.13, `\label{ProDualcy}`), the order-$4$ square-free
degenerate counterexample `(Fin 4, ex4orderOp, ex4orderHom)` (Example 4.14, `\label{ex4order}`),
and nontrivial positive and negative separation witnesses, strictly inside
`namespace Papers.«arxiv-2212.00274»`.

All declarations are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2212_00274

open YangBaxter
open scoped Papers.arxiv_2212_00274

/-! ### Section 5: Non-Degeneracy, Dual Hom-Cycle Sets, and Order-4 Counterexample -/

namespace HomCycleSet

/-- `Q` is $\Delta$-bijective iff `LeftQuasigroup.toQuad Q` is left-right non-degenerate. -/
theorem isDeltaBijective_iff_isLeftRightNondegenerate (Q : Type*) [HomCycleSet Q] :
    IsDeltaBijective Q ↔ YangBaxter.IsLeftRightNondegenerate (LeftQuasigroup.toQuad Q) := by
  rw [YangBaxter.isLeftRightNondegenerate_iff_left_and_right,
    LeftQuasigroup.isRightNondegenerate_toQuad_iff_isDeltaBijective]
  exact ⟨fun h ↦ ⟨LeftQuasigroup.isLeftNondegenerate_toQuad Q, h⟩, And.right⟩

/-- `Q` is $\Delta$-bijective iff `(LeftQuasigroup.toQuad Q, hom)` is a two-sided
non-degenerate involutive HYBE solution. -/
theorem isDeltaBijective_iff_isNDIHYBESolution (Q : Type*) [HomCycleSet Q] :
    IsDeltaBijective Q ↔
      IsNDIHYBESolution (LeftQuasigroup.toQuad Q) HomLeftQuasigroup.hom := by
  rw [isDeltaBijective_iff_isLeftRightNondegenerate, isNDIHYBESolution_iff]
  have h := isLNDIHYBESolution_toQuad Q
  exact ⟨fun hLR ↦ ⟨hLR, h.2.1, h.2.2⟩, And.left⟩

end HomCycleSet

/-- Unbundled non-degeneracy correspondence for `IsHomCycleSetMul op α`. -/
theorem isDeltaBijectiveMul_iff_isNDIHYBESolution_of_isHomCycleSetMul
    {X : Type*} {op : X → X → X} {α : X → X} (h : IsHomCycleSetMul op α) :
    IsDeltaBijectiveMul op ↔ IsNDIHYBESolution
      (@LeftQuasigroup.toQuad X (HomCycleSet.ofIsHomCycleSetMul h).toLeftQuasigroup) α := by
  let inst : HomCycleSet X := HomCycleSet.ofIsHomCycleSetMul h
  have h1 : IsDeltaBijectiveMul op ↔ @IsDeltaBijective X inst.toLeftQuasigroup.toMul := by
    rw [isDeltaBijective_iff, isDeltaBijectiveMul_iff]; rfl
  exact h1.trans (@HomCycleSet.isDeltaBijective_iff_isNDIHYBESolution X inst)

section CategoriesND

open CategoryTheory

universe u

/-- Bundled object for a non-degenerate ($\Delta$-bijective) Hom-cycle set ($\mathsf{ndHCS}$). -/
structure NDHomCycleSetCat : Type (u + 1) where
  /-- Carrier type. -/ carrier : Type u
  /-- Hom-cycle set structure. -/ [str : HomCycleSet carrier]
  /-- $\Delta$-bijectivity. -/
  [isDeltaBijective : @IsDeltaBijective carrier str.toLeftQuasigroup.toMul]

scoped[Papers.arxiv_2212_00274] attribute [instance]
  NDHomCycleSetCat.str NDHomCycleSetCat.isDeltaBijective

namespace NDHomCycleSetCat

/-- Morphisms in `NDHomCycleSetCat` are `HomLeftQuasigroupHom`. -/
@[ext] structure Hom (A B : NDHomCycleSetCat.{u}) : Type u where
  /-- Underlying `HomLeftQuasigroupHom`. -/
  hom : @HomLeftQuasigroupHom A.carrier B.carrier A.str.toHomLeftQuasigroup
    B.str.toHomLeftQuasigroup

lemma Hom.ext_apply {A B : NDHomCycleSetCat.{u}} {f g : Hom A B}
    (h : ∀ x : A.carrier, f.hom.toFun x = g.hom.toFun x) : f = g := by
  cases f; cases g; congr; exact HomLeftQuasigroupHom.ext h

/-- Category structure on `NDHomCycleSetCat`. -/
instance instCategory : Category.{u} NDHomCycleSetCat.{u} where
  Hom := Hom
  id A := ⟨@HomLeftQuasigroupHom.id A.carrier A.str.toHomLeftQuasigroup⟩
  comp {A B C} f g := ⟨@HomLeftQuasigroupHom.comp A.carrier B.carrier C.carrier
    A.str.toHomLeftQuasigroup B.str.toHomLeftQuasigroup C.str.toHomLeftQuasigroup g.hom f.hom⟩
  id_comp _ := Hom.ext_apply fun _ ↦ rfl
  comp_id _ := Hom.ext_apply fun _ ↦ rfl
  assoc _ _ _ := Hom.ext_apply fun _ ↦ rfl

lemma comp_toFun {A B C : NDHomCycleSetCat.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).hom.toFun = g.hom.toFun ∘ f.hom.toFun := rfl

private lemma eqToHom_toFun {A B : NDHomCycleSetCat.{u}} (h : A = B) (x : A.carrier) :
    (eqToHom h).hom.toFun x = cast (congr_arg carrier h) x := by subst h; rfl

private lemma mk_eq_mk {X : Type u} {c₁ c₂ : HomCycleSet X}
    {d₁ : @IsDeltaBijective X c₁.toLeftQuasigroup.toMul}
    {d₂ : @IsDeltaBijective X c₂.toLeftQuasigroup.toMul} (h : c₁ = c₂) :
    @mk X c₁ d₁ = @mk X c₂ d₂ := by subst h; rfl

end NDHomCycleSetCat

/-- Full subcategory inclusion $\mathsf{ndHCS} \hookrightarrow \mathsf{HCS}$. -/
@[expose] def ndHomCycleSetToHomCycleSet : NDHomCycleSetCat.{u} ⥤ HomCycleSetCat.{u} where
  obj C := @HomCycleSetCat.mk C.carrier C.str
  map f := ⟨f.hom⟩
  map_id _ := HomCycleSetCat.Hom.ext_apply fun _ ↦ rfl
  map_comp _ _ := HomCycleSetCat.Hom.ext_apply fun _ ↦ rfl

private def ndHomCycleSetToHomCycleSetFF : ndHomCycleSetToHomCycleSet.{u}.FullyFaithful :=
  ⟨fun f ↦ ⟨f.hom⟩, fun _ ↦ HomCycleSetCat.Hom.ext_apply fun _ ↦ rfl,
    fun _ ↦ NDHomCycleSetCat.Hom.ext_apply fun _ ↦ rfl⟩

/-- `ndHomCycleSetToHomCycleSet` is full. -/
instance instFullNDHomCycleSetToHomCycleSet : ndHomCycleSetToHomCycleSet.{u}.Full :=
  ndHomCycleSetToHomCycleSetFF.full

/-- `ndHomCycleSetToHomCycleSet` is faithful. -/
instance instFaithfulNDHomCycleSetToHomCycleSet : ndHomCycleSetToHomCycleSet.{u}.Faithful :=
  ndHomCycleSetToHomCycleSetFF.faithful

/-- Full subcategory inclusion $\mathsf{ndHCS} \hookrightarrow \mathsf{HQG}$. -/
@[expose] def ndHomCycleSetToHomLeftQuasigroup :
    NDHomCycleSetCat.{u} ⥤ HomLeftQuasigroupCat.{u} :=
  ndHomCycleSetToHomCycleSet.{u} ⋙ homCycleSetToHomLeftQuasigroup.{u}

private def ndHomCycleSetToHomLeftQuasigroupFF :
    ndHomCycleSetToHomLeftQuasigroup.{u}.FullyFaithful :=
  ndHomCycleSetToHomCycleSetFF.comp
    ⟨fun f ↦ ⟨f.hom⟩, fun _ ↦ HomLeftQuasigroupCat.Hom.ext_apply fun _ ↦ rfl,
      fun _ ↦ HomCycleSetCat.Hom.ext_apply fun _ ↦ rfl⟩

/-- `ndHomCycleSetToHomLeftQuasigroup` is full. -/
instance instFullNDHomCycleSetToHomLeftQuasigroup :
    ndHomCycleSetToHomLeftQuasigroup.{u}.Full :=
  ndHomCycleSetToHomLeftQuasigroupFF.full

/-- `ndHomCycleSetToHomLeftQuasigroup` is faithful. -/
instance instFaithfulNDHomCycleSetToHomLeftQuasigroup :
    ndHomCycleSetToHomLeftQuasigroup.{u}.Faithful :=
  ndHomCycleSetToHomLeftQuasigroupFF.faithful

/-- Bundled object for a two-sided non-degenerate involutive HYBE solution
($\mathsf{ndiS}_{\mathrm{hybe}}$). -/
structure NDIHomBraidCat : Type (u + 1) where
  /-- Carrier type. -/ carrier : Type u
  /-- Braid map. -/ sol : carrier × carrier → carrier × carrier
  /-- Endomorphism. -/ hom : carrier → carrier
  /-- Non-degeneracy. -/ isLeftRightNondegenerate : IsLeftRightNondegenerate sol
  /-- Involutivity. -/ involutive : Function.Involutive sol
  /-- HYBE compatibility. -/ isHYBE : IsHYBESolution sol hom

namespace NDIHomBraidCat

/-- Morphisms in `NDIHomBraidCat` are `IsHomQuadraticHom`. -/
@[ext] structure Hom (A B : NDIHomBraidCat.{u}) : Type u where
  /-- Underlying function. -/ toFun : A.carrier → B.carrier
  /-- Compatibility. -/ isHomQuadraticHom' : IsHomQuadraticHom A.sol A.hom B.sol B.hom toFun

/-- Category structure on `NDIHomBraidCat`. -/
instance instCategory : Category.{u} NDIHomBraidCat.{u} where
  Hom := Hom
  id A := ⟨id, isHomQuadraticHom_id A.sol A.hom⟩
  comp f g := ⟨g.toFun ∘ f.toFun, g.isHomQuadraticHom'.comp f.isHomQuadraticHom'⟩
  id_comp _ := Hom.ext rfl
  comp_id _ := Hom.ext rfl
  assoc _ _ _ := Hom.ext rfl

@[simp, grind =] lemma comp_toFun {A B C : NDIHomBraidCat.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).toFun = g.toFun ∘ f.toFun := rfl

private lemma eqToHom_toFun {A B : NDIHomBraidCat.{u}} (h : A = B) (x : A.carrier) :
    (eqToHom h).toFun x = cast (congr_arg carrier h) x := by subst h; rfl

private lemma mk_eq_mk {X : Type u} {r₁ r₂ : X × X → X × X} {α₁ α₂ : X → X}
    {hLR₁ : IsLeftRightNondegenerate r₁} {hI₁ : Function.Involutive r₁} {hY₁ : IsHYBESolution r₁ α₁}
    {hLR₂ : IsLeftRightNondegenerate r₂} {hI₂ : Function.Involutive r₂} {hY₂ : IsHYBESolution r₂ α₂}
    (hr : r₁ = r₂) (hα : α₁ = α₂) :
    mk X r₁ α₁ hLR₁ hI₁ hY₁ = mk X r₂ α₂ hLR₂ hI₂ hY₂ := by subst hr; subst hα; rfl

end NDIHomBraidCat

/-- Full subcategory inclusion $\mathsf{ndiS}_{\mathrm{hybe}} \hookrightarrow
\mathsf{S}_{\mathrm{hybe}}$. -/
@[expose] def ndiHomBraidToLNDIHomBraid : NDIHomBraidCat.{u} ⥤ LNDIHomBraidCat.{u} where
  obj A := ⟨A.carrier, A.sol, A.hom, A.isLeftRightNondegenerate.1, A.involutive, A.isHYBE⟩
  map f := ⟨f.toFun, f.isHomQuadraticHom'⟩
  map_id _ := LNDIHomBraidCat.Hom.ext rfl
  map_comp _ _ := LNDIHomBraidCat.Hom.ext rfl

private def ndiHomBraidToLNDIHomBraidFF : ndiHomBraidToLNDIHomBraid.{u}.FullyFaithful :=
  ⟨fun f ↦ ⟨f.toFun, f.isHomQuadraticHom'⟩, fun _ ↦ LNDIHomBraidCat.Hom.ext rfl,
    fun _ ↦ NDIHomBraidCat.Hom.ext rfl⟩

/-- `ndiHomBraidToLNDIHomBraid` is full. -/
instance instFullNDIHomBraidToLNDIHomBraid : ndiHomBraidToLNDIHomBraid.{u}.Full :=
  ndiHomBraidToLNDIHomBraidFF.full

/-- `ndiHomBraidToLNDIHomBraid` is faithful. -/
instance instFaithfulNDIHomBraidToLNDIHomBraid : ndiHomBraidToLNDIHomBraid.{u}.Faithful :=
  ndiHomBraidToLNDIHomBraidFF.faithful

/-- Full subcategory inclusion $\mathsf{ndiS}_{\mathrm{hybe}} \hookrightarrow \mathsf{HQS}$. -/
@[expose] def ndiHomBraidToLNDIHomQuad : NDIHomBraidCat.{u} ⥤ LNDIHomQuadCat.{u} :=
  ndiHomBraidToLNDIHomBraid.{u} ⋙ lndiHomBraidToLNDIHomQuad.{u}

private def ndiHomBraidToLNDIHomQuadFF : ndiHomBraidToLNDIHomQuad.{u}.FullyFaithful :=
  ndiHomBraidToLNDIHomBraidFF.comp
    ⟨fun f ↦ ⟨f.toFun, f.isHomQuadraticHom'⟩, fun _ ↦ LNDIHomQuadCat.Hom.ext rfl,
      fun _ ↦ LNDIHomBraidCat.Hom.ext rfl⟩

/-- `ndiHomBraidToLNDIHomQuad` is full. -/
instance instFullNDIHomBraidToLNDIHomQuad : ndiHomBraidToLNDIHomQuad.{u}.Full :=
  ndiHomBraidToLNDIHomQuadFF.full

/-- `ndiHomBraidToLNDIHomQuad` is faithful. -/
instance instFaithfulNDIHomBraidToLNDIHomQuad : ndiHomBraidToLNDIHomQuad.{u}.Faithful :=
  ndiHomBraidToLNDIHomQuadFF.faithful

/-- Functor $G : \mathsf{ndiS}_{\mathrm{hybe}} \to \mathsf{ndHCS}$. -/
@[expose] noncomputable def ndiHomBraidToNDHomCycleSet :
    NDIHomBraidCat.{u} ⥤ NDHomCycleSetCat.{u} where
  obj A := @NDHomCycleSetCat.mk A.carrier
    ((isLNDIHYBESolution_iff_isLeftNondegenerate A.sol A.hom).mpr
      ⟨A.isLeftRightNondegenerate.1, A.involutive, A.isHYBE⟩).toHomCycleSet
    ((@HomCycleSet.isDeltaBijective_iff_isNDIHYBESolution A.carrier
      ((isLNDIHYBESolution_iff_isLeftNondegenerate A.sol A.hom).mpr
        ⟨A.isLeftRightNondegenerate.1, A.involutive, A.isHYBE⟩).toHomCycleSet).mpr (by
      simp only [IsLNDIHYBESolution.toQuad_toHomCycleSet]
      exact ⟨A.isLeftRightNondegenerate, A.involutive, A.isHYBE⟩))
  map {A B} f := ⟨(homQuadraticHomEquivHomLeftQuasigroupHom
    A.isLeftRightNondegenerate.1 A.involutive A.isHYBE.1
    B.isLeftRightNondegenerate.1 B.involutive B.isHYBE.1)
    ⟨f.toFun, f.isHomQuadraticHom'⟩⟩
  map_id _ := NDHomCycleSetCat.Hom.ext_apply fun _ ↦ rfl
  map_comp _ _ := NDHomCycleSetCat.Hom.ext_apply fun _ ↦ rfl

/-- Functor $S : \mathsf{ndHCS} \to \mathsf{ndiS}_{\mathrm{hybe}}$. -/
@[expose] def ndHomCycleSetToNDIHomBraid : NDHomCycleSetCat.{u} ⥤ NDIHomBraidCat.{u} where
  obj C := ⟨C.carrier, LeftQuasigroup.toQuad C.carrier, HomLeftQuasigroup.hom,
    (HomCycleSet.isDeltaBijective_iff_isLeftRightNondegenerate C.carrier).mp C.isDeltaBijective,
    LeftQuasigroup.involutive_toQuad C.carrier,
    (HomCycleSet.isLNDIHYBESolution_toQuad C.carrier).2.2⟩
  map f := ⟨(homCycleSetToLNDIHomBraid.map (ndHomCycleSetToHomCycleSet.map f)).toFun,
    (homCycleSetToLNDIHomBraid.map (ndHomCycleSetToHomCycleSet.map f)).isHomQuadraticHom'⟩
  map_id _ := NDIHomBraidCat.Hom.ext rfl
  map_comp _ _ := NDIHomBraidCat.Hom.ext rfl

/-- Strict composition identity $S \circ G = \mathrm{Id}_{\mathsf{ndiS}_{\mathrm{hybe}}}$. -/
theorem ndiHomBraidToNDHomCycleSet_comp_ndHomCycleSetToNDIHomBraid :
    ndiHomBraidToNDHomCycleSet.{u} ⋙ ndHomCycleSetToNDIHomBraid.{u} = 𝟭 NDIHomBraidCat.{u} :=
  CategoryTheory.Functor.ext
    (fun ⟨_, _, _, hLR, hI, _⟩ ↦
      NDIHomBraidCat.mk_eq_mk (IsLeftNondegenerate.toQuad_toLeftQuasigroup hLR.1 hI) rfl)
    fun _ _ _ ↦ NDIHomBraidCat.Hom.ext <| funext fun _ ↦ by
      simp only [NDIHomBraidCat.comp_toFun, Function.comp_apply, NDIHomBraidCat.eqToHom_toFun,
        Functor.id_map]
      rfl

/-- Strict composition identity $G \circ S = \mathrm{Id}_{\mathsf{ndHCS}}$. -/
theorem ndHomCycleSetToNDIHomBraid_comp_ndiHomBraidToNDHomCycleSet :
    ndHomCycleSetToNDIHomBraid.{u} ⋙ ndiHomBraidToNDHomCycleSet.{u} = 𝟭 NDHomCycleSetCat.{u} :=
  CategoryTheory.Functor.ext
    (fun C ↦ by cases C with | @mk X inst _ =>
      exact NDHomCycleSetCat.mk_eq_mk (@HomCycleSet.toHomCycleSet_toQuad X inst))
    fun _ _ _ ↦ NDHomCycleSetCat.Hom.ext_apply fun _ ↦ by
      simp only [NDHomCycleSetCat.comp_toFun, Function.comp_apply, NDHomCycleSetCat.eqToHom_toFun,
        Functor.id_map]
      rfl

/-- Categorical equivalence (isomorphism) $\mathsf{ndiS}_{\mathrm{hybe}} \simeq \mathsf{ndHCS}$
(Corollary 4.12, `\label{CorNhcstoHybe}`). -/
@[expose] noncomputable def ndiHomBraidEquivNDHomCycleSet :
    NDIHomBraidCat.{u} ≌ NDHomCycleSetCat.{u} :=
  CategoryTheory.Equivalence.mk ndiHomBraidToNDHomCycleSet ndHomCycleSetToNDIHomBraid
    (eqToIso ndiHomBraidToNDHomCycleSet_comp_ndHomCycleSetToNDIHomBraid.symm)
    (eqToIso ndHomCycleSetToNDIHomBraid_comp_ndiHomBraidToNDHomCycleSet)

end CategoriesND

namespace HomCycleSet

section Dual

variable (Q : Type*) [inst : HomCycleSet Q] [IsDeltaBijective Q]

private lemma dual_ldiv_mul_cancel (x y : Q) :
    LeftQuasigroup.ldiv (deltaDualOp Q x y) x * deltaDualOp Q x y = y := by
  have hld := LeftQuasigroup.ldiv_eq_iff.mpr (mul_deltaDualOp_cancel x y)
  rw [hld]
  exact mul_deltaDualOp_cancel y x

private theorem dualSwapSol :
    IsLNDIHYBESolution (swapConj (LeftQuasigroup.toQuad Q)) HomLeftQuasigroup.hom :=
  ((isNDIHYBESolution_swapConj_iff (LeftQuasigroup.toQuad Q) HomLeftQuasigroup.hom).mpr
    ((isDeltaBijective_iff_isNDIHYBESolution Q).mp inferInstance)).isLNDIHYBESolution

private lemma dualSwapSol_mul_eq (x y : Q) :
    @HMul.hMul Q Q Q (@instHMul Q (dualSwapSol Q).toHomCycleSet.toLeftQuasigroup.toMul) x y =
      deltaDualOp Q x y := by
  have hL : IsLeftNondegenerate (swapConj (LeftQuasigroup.toQuad Q)) := (dualSwapSol Q).1
  rw [IsLNDIHYBESolution.toHomCycleSet_mul]
  apply (hL.leftPerm x).injective
  rw [Equiv.apply_symm_apply]
  change y = (hL.leftPerm x) (deltaDualOp Q x y)
  rw [IsLeftNondegenerate.leftPerm_apply, swapConj_apply, Prod.fst_swap,
    LeftQuasigroup.toQuad_apply]
  exact (dual_ldiv_mul_cancel Q x y).symm

/-- The dual operation `deltaDualOp Q` of a non-degenerate Hom-cycle set satisfies
`IsHomCycleSetMul (deltaDualOp Q) HomLeftQuasigroup.hom`. -/
theorem isHomCycleSetMul_deltaDualOp : IsHomCycleSetMul (deltaDualOp Q) HomLeftQuasigroup.hom := by
  have hs := @isHomCycleSetMul Q (dualSwapSol Q).toHomCycleSet
  have hmul : (fun x y : Q ↦ @HMul.hMul Q Q Q
      (@instHMul Q (dualSwapSol Q).toHomCycleSet.toLeftQuasigroup.toMul) x y) =
      deltaDualOp Q := funext fun x ↦ funext fun y ↦ dualSwapSol_mul_eq Q x y
  have hhom : @HomLeftQuasigroup.hom Q (dualSwapSol Q).toHomCycleSet.toHomLeftQuasigroup =
      HomLeftQuasigroup.hom :=
    funext (IsLNDIHYBESolution.toHomCycleSet_hom (dualSwapSol Q))
  rwa [hmul, hhom] at hs

/-- Bonatto's dual operation `deltaDualOp Q` equips any non-degenerate Hom-cycle set `(Q, ·, α)`
with a `HomCycleSet` structure `(Q, ∘, α)`. -/
@[expose, instance_reducible] noncomputable def dual : HomCycleSet Q where
  mul := deltaDualOp Q
  ldiv x y := @HMul.hMul Q Q Q (@instHMul Q inst.toLeftQuasigroup.toMul)
    (@LeftQuasigroup.ldiv Q inst.toLeftQuasigroup y x) y
  mul_ldiv_cancel x y := by
    change deltaDualOp Q x (@HMul.hMul Q Q Q (@instHMul Q inst.toLeftQuasigroup.toMul)
      (@LeftQuasigroup.ldiv Q inst.toLeftQuasigroup y x) y) = y
    have hc := @deltaDualOp_mul_cancel Q inst.toLeftQuasigroup.toMul _ y
      (@LeftQuasigroup.ldiv Q inst.toLeftQuasigroup y x)
    rwa [@LeftQuasigroup.mul_ldiv_cancel Q inst.toLeftQuasigroup y x] at hc
  ldiv_mul_cancel x y := by
    change @HMul.hMul Q Q Q (@instHMul Q inst.toLeftQuasigroup.toMul)
      (@LeftQuasigroup.ldiv Q inst.toLeftQuasigroup (deltaDualOp Q x y) x)
      (deltaDualOp Q x y) = y
    have hld := (@LeftQuasigroup.ldiv_eq_iff Q inst.toLeftQuasigroup
      (deltaDualOp Q x y) x (deltaDualOp Q y x)).mpr
      (@mul_deltaDualOp_cancel Q inst.toLeftQuasigroup.toMul _ x y)
    rw [hld]
    exact @mul_deltaDualOp_cancel Q inst.toLeftQuasigroup.toMul _ y x
  hom := @HomLeftQuasigroup.hom Q inst.toHomLeftQuasigroup
  hom_mul x y := by
    change @HomLeftQuasigroup.hom Q inst.toHomLeftQuasigroup (deltaDualOp Q x y) =
      deltaDualOp Q (@HomLeftQuasigroup.hom Q inst.toHomLeftQuasigroup x)
        (@HomLeftQuasigroup.hom Q inst.toHomLeftQuasigroup y)
    have hx := congr_arg (@HomLeftQuasigroup.hom Q inst.toHomLeftQuasigroup)
      (@mul_deltaDualOp_cancel Q inst.toLeftQuasigroup.toMul _ x y)
    have hy := congr_arg (@HomLeftQuasigroup.hom Q inst.toHomLeftQuasigroup)
      (@mul_deltaDualOp_cancel Q inst.toLeftQuasigroup.toMul _ y x)
    simp only [@HomLeftQuasigroup.hom_mul Q inst.toHomLeftQuasigroup] at hx hy
    conv_rhs => rw [← hx, ← hy]
    exact (@deltaDualOp_mul_cancel Q inst.toLeftQuasigroup.toMul _ _ _).symm
  hom_cycle_eq₁ := (isHomCycleSetMul_deltaDualOp Q).2.1
  hom_cycle_eq₂ := (isHomCycleSetMul_deltaDualOp Q).2.2.1
  hom_cycle_eq₃ := (isHomCycleSetMul_deltaDualOp Q).2.2.2

@[simp] lemma dual_mul (x y : Q) :
    @HMul.hMul Q Q Q (@instHMul Q (dual Q).toLeftQuasigroup.toMul) x y = deltaDualOp Q x y := rfl

@[simp] lemma dual_ldiv (x y : Q) :
    @LeftQuasigroup.ldiv Q (dual Q).toLeftQuasigroup x y = LeftQuasigroup.ldiv y x * y := rfl

@[simp] lemma dual_hom (x : Q) :
    @HomLeftQuasigroup.hom Q (dual Q).toHomLeftQuasigroup x = HomLeftQuasigroup.hom x := rfl

/-- The quadratic map of `HomCycleSet.dual Q` is `swapConj (LeftQuasigroup.toQuad Q)`. -/
theorem toQuad_dual :
    @LeftQuasigroup.toQuad Q (dual Q).toLeftQuasigroup =
      swapConj (LeftQuasigroup.toQuad Q) := by
  funext ⟨x, y⟩
  change (LeftQuasigroup.ldiv y x * y, deltaDualOp Q (LeftQuasigroup.ldiv y x * y) x) =
    (LeftQuasigroup.ldiv y x * y, LeftQuasigroup.ldiv y x)
  exact Prod.ext rfl (by
    have hc := deltaDualOp_mul_cancel (LeftQuasigroup.ldiv y x) y
    rwa [LeftQuasigroup.mul_ldiv_cancel y x] at hc)

/-- The dual Hom-cycle set `HomCycleSet.dual Q` is $\Delta$-bijective. -/
theorem instIsDeltaBijectiveDual : @IsDeltaBijective Q (dual Q).toLeftQuasigroup.toMul :=
  @IsDeltaBijective.mk Q (dual Q).toLeftQuasigroup.toMul (isDeltaBijectiveMul_deltaDualOp Q)

end Dual

end HomCycleSet

/-- Multiplication operation on `Fin 4` of the order-$4$ square-free degenerate Hom-cycle set. -/
@[expose] def ex4orderOp (x : Fin 4) : Fin 4 → Fin 4 :=
  if x = 2 then ⇑(Equiv.swap (1 : Fin 4) 3) else if x = 3 then ⇑(Equiv.swap (1 : Fin 4) 2) else id

lemma ex4orderOp_def (x : Fin 4) : ex4orderOp x =
    if x = 2 then ⇑(Equiv.swap (1 : Fin 4) 3)
    else if x = 3 then ⇑(Equiv.swap (1 : Fin 4) 2) else id := rfl

@[simp, grind =] lemma ex4orderOp_zero (y : Fin 4) : ex4orderOp 0 y = y := rfl
@[simp, grind =] lemma ex4orderOp_one (y : Fin 4) : ex4orderOp 1 y = y := rfl
@[simp, grind =] lemma ex4orderOp_two (y : Fin 4) : ex4orderOp 2 y = Equiv.swap 1 3 y := rfl
@[simp, grind =] lemma ex4orderOp_three (y : Fin 4) : ex4orderOp 3 y = Equiv.swap 1 2 y := rfl

/-- Constant endomorphism $x \mapsto 0$ on `Fin 4` for `ex4orderOp`. -/
@[expose] def ex4orderHom : Fin 4 → Fin 4 := fun _ ↦ 0

lemma ex4orderHom_def : ex4orderHom = fun _ : Fin 4 ↦ (0 : Fin 4) := rfl

@[simp, grind =] lemma ex4orderHom_apply (x : Fin 4) : ex4orderHom x = 0 := rfl

private lemma bijective_ex4orderOp (x : Fin 4) : Function.Bijective (ex4orderOp x) := by
  fin_cases x <;> first | exact Function.bijective_id | exact (Equiv.swap _ _).bijective

/-- `(Fin 4, ex4orderOp, ex4orderHom)` is a Hom-cycle set. -/
theorem isHomCycleSetMul_ex4order : IsHomCycleSetMul ex4orderOp ex4orderHom := by
  rw [isHomCycleSetMul_iff, isHomLeftQuasigroupMul_iff, isLeftQuasigroupMul_iff]
  exact ⟨⟨bijective_ex4orderOp, by decide⟩, by decide, by decide, by decide⟩

/-- `(Fin 4, ex4orderOp, ex4orderHom)` is square-free: `ex4orderOp x x = x`. -/
theorem ex4orderOp_self (x : Fin 4) : ex4orderOp x x = x := by fin_cases x <;> rfl

/-- Explicit diagonal collision $\Delta(2, 3) = (1, 1) = \Delta(1, 1)$ in `ex4orderOp`. -/
theorem ex4order_diag_collision :
    (ex4orderOp 2 3, ex4orderOp 3 2) = (1, 1) ∧ (ex4orderOp 1 1, ex4orderOp 1 1) = (1, 1) := by
  decide

/-- The finite square-free Hom-cycle set `(Fin 4, ex4orderOp, ex4orderHom)` is not
$\Delta$-bijective. -/
theorem not_isDeltaBijectiveMul_ex4order : ¬ IsDeltaBijectiveMul ex4orderOp := by
  intro h
  have h12 : ((2 : Fin 4), (3 : Fin 4)) = (1, 1) := h.1 (by decide :
    (ex4orderOp 2 3, ex4orderOp 3 2) = (ex4orderOp 1 1, ex4orderOp 1 1))
  exact Fin.ne_of_val_ne (by decide) (congr_arg Prod.fst h12)

/-- Bundled `HomCycleSetCat` object for the order-$4$ square-free degenerate Hom-cycle set. -/
@[expose] noncomputable def ex4orderHomCycleSetCat : HomCycleSetCat.{0} :=
  @HomCycleSetCat.mk (Fin 4) (HomCycleSet.ofIsHomCycleSetMul isHomCycleSetMul_ex4order)

/-- Bundled `HomLeftQuasigroupCat` object for the order-$4$ square-free degenerate Hom-cycle set. -/
@[expose] noncomputable def ex4orderHomLeftQuasigroupCat : HomLeftQuasigroupCat.{0} :=
  homCycleSetToHomLeftQuasigroup.obj ex4orderHomCycleSetCat

/-! ### Section 6: Nontrivial Positive and Negative Separation Witnesses -/

section Witnesses

/-- Positive witness for `IsHomLeftQuasigroupMul` on a nontrivial carrier with $\alpha \neq
\mathrm{id}$. -/
theorem exists_nontrivial_isHomLeftQuasigroupMul :
    ∃ (X : Type) (op : X → X → X) (α : X → X),
      Nontrivial X ∧ α ≠ id ∧ IsHomLeftQuasigroupMul op α :=
  ⟨Fin 4, ex4orderOp, ex4orderHom, inferInstance,
    fun h ↦ Fin.ne_of_val_ne (by decide) (congr_fun h 1), isHomCycleSetMul_ex4order.1⟩

/-- Negative witness for `IsHomLeftQuasigroupMul` on a nontrivial carrier. -/
theorem exists_nontrivial_not_isHomLeftQuasigroupMul :
    ∃ (X : Type) (op : X → X → X) (α : X → X), Nontrivial X ∧ ¬ IsHomLeftQuasigroupMul op α :=
  ⟨ℤ, fun _ _ ↦ 0, id, inferInstance, fun h ↦ zero_ne_one (@(h.1 0).1 0 1 rfl)⟩

/-- Separation witness on `Fin 4` exhibiting a nontrivial Hom-cycle set whose operation fails
`YangBaxter.IsCycleSetMul`. -/
theorem exists_nontrivial_isHomCycleSetMul_and_not_isCycleSetMul :
    ∃ (X : Type) (op : X → X → X) (α : X → X),
      Nontrivial X ∧ IsHomCycleSetMul op α ∧ ¬ YangBaxter.IsCycleSetMul op := by
  refine ⟨Fin 4, ex4orderOp, ex4orderHom, inferInstance, isHomCycleSetMul_ex4order, fun h ↦ ?_⟩
  have h23 : ex4orderOp (ex4orderOp 2 3) (ex4orderOp 2 1) =
      ex4orderOp (ex4orderOp 3 2) (ex4orderOp 3 1) := h.2 2 3 1
  revert h23
  decide

/-- Positive witness for `IsHomCycleSetMul` on a nontrivial carrier. -/
theorem exists_nontrivial_isHomCycleSetMul :
    ∃ (X : Type) (op : X → X → X) (α : X → X), Nontrivial X ∧ IsHomCycleSetMul op α :=
  ⟨Fin 4, ex4orderOp, ex4orderHom, inferInstance, isHomCycleSetMul_ex4order⟩

/-- Negative witness for `IsHomCycleSetMul` on a nontrivial carrier. -/
theorem exists_nontrivial_not_isHomCycleSetMul :
    ∃ (X : Type) (op : X → X → X) (α : X → X), Nontrivial X ∧ ¬ IsHomCycleSetMul op α :=
  ⟨ℤ, fun _ _ ↦ 0, id, inferInstance, fun h ↦ zero_ne_one (@(h.1.1 0).1 0 1 rfl)⟩

/-- Positive witness on `ℤ` for a nontrivial non-degenerate ($\Delta$-bijective) Hom-cycle set
with $\alpha \neq \mathrm{id}$. -/
theorem exists_nontrivial_isHomCycleSetMul_and_isDeltaBijectiveMul :
    ∃ (X : Type) (op : X → X → X) (α : X → X),
      Nontrivial X ∧ α ≠ id ∧ IsHomCycleSetMul op α ∧ IsDeltaBijectiveMul op :=
  ⟨ℤ, fun _ y ↦ y, fun x ↦ x + 1, inferInstance, fun h ↦ by
    have h0 : (0 : ℤ) + 1 = 0 := congr_fun h 0
    omega,
   isHomCycleSetMul_rightZero (fun x : ℤ ↦ x + 1), isDeltaBijectiveMul_rightZero ℤ⟩

end Witnesses

end Papers.arxiv_2212_00274
