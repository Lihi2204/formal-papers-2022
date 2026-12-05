module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. G. Styrt, "Elements of a Lie algebra
   acting nilpotently in all its representations", arXiv:2209.13309,
   https://arxiv.org/abs/2209.13309. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Algebra.Lie.GeneralLinear.Basic
public import TauCeti.Algebra.Lie.GeneralLinear.Radical
public import TauCeti.Algebra.Lie.Solvable.Basic
public import Papers.arxiv_2209_13309.Derivations
public import Papers.arxiv_2209_13309.Semisimple
public import Papers.arxiv_2209_13309.Weights

/-!
# Elements of a Lie algebra acting nilpotently in all its representations

This module formalizes the main theorem (Theorem 1) and its proof from §§1 and 3 of
O. G. Styrt, *"Elements of a Lie algebra acting nilpotently in all its representations"*
(`arXiv:2209.13309`), together with non-vacuity and sharpness checks on `gl_2(k)`, under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2209_13309.toEnd_compHom_mkQ` and
  `Papers.arxiv_2209_13309.isNilpotent_toEnd_mkQ_of_forall_isNilpotent`: representations of a
  quotient Lie algebra `g ⧸ a` pull back along `a.mkQ`, preserving nilpotence of action.
* `Papers.arxiv_2209_13309.mem_derivedSeries_one_of_forall_isNilpotent` and
  `Papers.arxiv_2209_13309.quotientRadical_mem_nilpotentSet_of_forall_isNilpotent`: the
  necessity direction `(1) → (2)` of Theorem 1.
* `Papers.arxiv_2209_13309.exists_lie_add_mem_radical_inf_derivedSeries`,
  `Papers.arxiv_2209_13309.isNilpotent_toEnd_of_isIrreducible`,
  `Papers.arxiv_2209_13309.exists_compositionSeries_lieSubmodule`,
  `Papers.arxiv_2209_13309.isNilpotent_toEnd_of_forall_isIrreducible`, and
  `Papers.arxiv_2209_13309.isNilpotent_toEnd_of_mem_derivedSeries_and_quotientRadical`: the
  sufficiency direction `(2) → (1)` of Theorem 1.
* `Papers.arxiv_2209_13309.forall_isNilpotent_toEnd_iff_mem_derivedSeries_and_quotientRadical`:
  **Theorem 1**, over an algebraically closed field `k` of characteristic zero and for a
  finite-dimensional Lie algebra `g`, an element `a : g` acts nilpotently on every
  finite-dimensional `g`-module if and only if `a ∈ [g, g]` and its image in `g ⧸ rad g` lies
  in the nilpotent cone `N_{g ⧸ rad g}`.
* `Papers.arxiv_2209_13309.glTwo_single_zero_one_mem_and_nilpotent`,
  `Papers.arxiv_2209_13309.glTwo_one_quotientRadical_mem_nilpotentSet_and_not_isNilpotent`, and
  `Papers.arxiv_2209_13309.glTwo_diag_mem_derivedSeries_and_not_isNilpotent`: non-vacuity and
  sharpness witnesses on `gl_2(k)`.

## Source correspondence

* Section 1, Theorem 1 (, lines 606–611):
  `forall_isNilpotent_toEnd_iff_mem_derivedSeries_and_quotientRadical`.
* Section 3, quotient-induced representations (lines 714–716):
  `toEnd_compHom_mkQ`, `isNilpotent_toEnd_mkQ_of_forall_isNilpotent`.
* Section 3, direction `(1) → (2)` (lines 710–726):
  `mem_derivedSeries_one_of_forall_isNilpotent`,
  `quotientRadical_mem_nilpotentSet_of_forall_isNilpotent`.
* Section 3, direction `(2) → (1)` (lines 728–740):
  `exists_lie_add_mem_radical_inf_derivedSeries`, `isNilpotent_toEnd_of_isIrreducible`,
  `exists_compositionSeries_lieSubmodule`, `isNilpotent_toEnd_of_forall_isIrreducible`,
  `isNilpotent_toEnd_of_mem_derivedSeries_and_quotientRadical`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_13309

open LieAlgebra LieModule Module

universe u_k u_g u_v

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Quotient-induced representations -/

section QuotientAction

/-- Pulling back a representation of `g ⧸ a` along `a.mkQ` acts at `x : g` by the action of
`a.mkQ x`. -/
theorem toEnd_compHom_mkQ
    {k : Type*} {g : Type*} [CommRing k] [LieRing g] [LieAlgebra k g]
    (a : LieIdeal k g) (V : Type*) [AddCommGroup V] [Module k V]
    [LieRingModule (g ⧸ a) V] [LieModule k (g ⧸ a) V] (x : g) :
    (let _ := LieRingModule.compLieHom V a.mkQ
     let _ := LieModule.compLieHom V a.mkQ
     LieModule.toEnd k g V x) =
      LieModule.toEnd k (g ⧸ a) V (a.mkQ x) :=
  LinearMap.ext fun _ => rfl

/-- If `x : g` acts nilpotently on all finite-dimensional `g`-modules in `Type (max u_k u_g)`,
then `a.mkQ x` acts nilpotently on all finite-dimensional `(g ⧸ a)`-modules in the same
universe. -/
theorem isNilpotent_toEnd_mkQ_of_forall_isNilpotent
    {k : Type u_k} {g : Type u_g} [Field k] [LieRing g] [LieAlgebra k g]
    (a : LieIdeal k g) {x : g}
    (hx : ∀ (V : Type (max u_k u_g)) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      [LieRingModule g V] [LieModule k g V], IsNilpotent (LieModule.toEnd k g V x))
    (V : Type (max u_k u_g)) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [LieRingModule (g ⧸ a) V] [LieModule k (g ⧸ a) V] :
    IsNilpotent (LieModule.toEnd k (g ⧸ a) V (a.mkQ x)) := by
  let _ := LieRingModule.compLieHom V a.mkQ
  let _ := LieModule.compLieHom V a.mkQ
  have h := hx V
  rwa [toEnd_compHom_mkQ a V x] at h

end QuotientAction

/-! ### Direction `(1) → (2)` of Theorem 1 -/

section Necessity

private lemma lie_eq_zero_quotient_derivedSeries
    {k : Type*} {g : Type*} [CommRing k] [LieRing g] [LieAlgebra k g]
    (x y : g ⧸ LieAlgebra.derivedSeries k g 1) : ⁅x, y⁆ = 0 := by
  obtain ⟨x', rfl⟩ := (LieAlgebra.derivedSeries k g 1).surjective_mkQ x
  obtain ⟨y', rfl⟩ := (LieAlgebra.derivedSeries k g 1).surjective_mkQ y
  rw [← LieHom.map_lie, LieIdeal.mkQ_eq_zero]
  exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x') (LieSubmodule.mem_top y')

@[instance_reducible]
private def abelianFunctionalLieRingModule
    {k : Type u_k} {g : Type u_g} [Field k] [LieRing g] [LieAlgebra k g]
    (ξ : Module.Dual k (g ⧸ LieAlgebra.derivedSeries k g 1)) :
    LieRingModule (g ⧸ LieAlgebra.derivedSeries k g 1) (ULift.{u_g} k) where
  bracket x v := ξ x • v
  add_lie x y v := by rw [map_add, add_smul]
  lie_add x v w := by rw [smul_add]
  leibniz_lie x y v := by
    rw [lie_eq_zero_quotient_derivedSeries x y, map_zero, zero_smul, zero_add]
    ext; simp [mul_left_comm]

private lemma abelianFunctionalLieModule
    {k : Type u_k} {g : Type u_g} [Field k] [LieRing g] [LieAlgebra k g]
    (ξ : Module.Dual k (g ⧸ LieAlgebra.derivedSeries k g 1)) :
    @LieModule k (g ⧸ LieAlgebra.derivedSeries k g 1) (ULift.{u_g} k) _ _ _ _ _
      (abelianFunctionalLieRingModule ξ) :=
  let _ := abelianFunctionalLieRingModule ξ
  { smul_lie := fun c x v => by
      change ξ (c • x) • v = c • (ξ x • v); rw [map_smul, smul_eq_mul, mul_smul]
    lie_smul := fun c x v => by
      change ξ x • (c • v) = c • (ξ x • v); exact smul_comm (ξ x) c v }

private lemma abelianFunctional_toEnd_pow_up_one
    {k : Type u_k} {g : Type u_g} [Field k] [LieRing g] [LieAlgebra k g]
    (ξ : Module.Dual k (g ⧸ LieAlgebra.derivedSeries k g 1))
    (y : g ⧸ LieAlgebra.derivedSeries k g 1) :
    ∀ n : ℕ,
      let _ := abelianFunctionalLieRingModule ξ
      let _ := abelianFunctionalLieModule ξ
      ((LieModule.toEnd k (g ⧸ LieAlgebra.derivedSeries k g 1) (ULift.{u_g} k) y) ^ n)
        (ULift.up (1 : k)) = ULift.up ((ξ y) ^ n)
  | 0 => by dsimp only; simp
  | n + 1 => by
    dsimp only
    let _ := abelianFunctionalLieRingModule ξ
    let _ := abelianFunctionalLieModule ξ
    rw [pow_succ', mul_apply_eq_comp, abelianFunctional_toEnd_pow_up_one ξ y n]
    ext; change ξ y * (ξ y) ^ n = (ξ y) ^ (n + 1); rw [← pow_succ']

/-- If an element `a` of a Lie algebra `g` over a field `k` acts nilpotently on every
finite-dimensional `g`-module in `Type (max u_k u_g)`, then `a ∈ LieAlgebra.derivedSeries k g 1`. -/
theorem mem_derivedSeries_one_of_forall_isNilpotent
    {k : Type u_k} {g : Type u_g} [Field k] [LieRing g] [LieAlgebra k g] {a : g}
    (ha : ∀ (V : Type (max u_k u_g)) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      [LieRingModule g V] [LieModule k g V], IsNilpotent (LieModule.toEnd k g V a)) :
    a ∈ LieAlgebra.derivedSeries k g 1 := by
  let I := LieAlgebra.derivedSeries k g 1
  rw [← LieIdeal.mkQ_eq_zero, ← Module.forall_dual_apply_eq_zero_iff k]
  intro ξ
  let _ := abelianFunctionalLieRingModule ξ
  let _ := abelianFunctionalLieModule ξ
  obtain ⟨n, hn⟩ := isNilpotent_toEnd_mkQ_of_forall_isNilpotent I ha (ULift.{u_g} k)
  have hpow := LinearMap.congr_fun hn (ULift.up (1 : k))
  rw [abelianFunctional_toEnd_pow_up_one ξ (I.mkQ a) n, LinearMap.zero_apply] at hpow
  have hzero : (ξ (I.mkQ a)) ^ n = 0 := congrArg ULift.down hpow
  clear hn hpow
  induction n with
  | zero => simp at hzero
  | succ m ih =>
    rw [pow_succ'] at hzero
    rcases mul_eq_zero.mp hzero with h1 | hm
    · exact h1
    · exact ih hm

@[instance_reducible]
private def uliftAdLieRingModule
    {h : Type u_g} [LieRing h] :
    LieRingModule h (ULift.{u_k} h) where
  bracket x v := ULift.up ⁅x, v.down⁆
  add_lie x y v := by ext; exact add_lie x y v.down
  lie_add x v w := by ext; exact lie_add x v.down w.down
  leibniz_lie x y v := by ext; exact leibniz_lie x y v.down

private lemma uliftAdLieModule
    {k : Type u_k} {h : Type u_g} [CommRing k] [LieRing h] [LieAlgebra k h] :
    @LieModule k h (ULift.{u_k} h) _ _ _ _ _ (uliftAdLieRingModule (h := h)) :=
  let _ := uliftAdLieRingModule (h := h)
  { smul_lie := fun c x v => by ext; exact smul_lie c x v.down
    lie_smul := fun c x v => by ext; exact lie_smul c x v.down }

/-- If an element `a` of a finite-dimensional Lie algebra `g` over a field `k` acts nilpotently on
every finite-dimensional `g`-module in `Type (max u_k u_g)`, then its image in
`g ⧸ LieAlgebra.radical k g` lies in `nilpotentSet k (g ⧸ LieAlgebra.radical k g)`. -/
theorem quotientRadical_mem_nilpotentSet_of_forall_isNilpotent
    {k : Type u_k} {g : Type u_g} [Field k] [LieRing g] [LieAlgebra k g]
    [FiniteDimensional k g] {a : g}
    (ha : ∀ (V : Type (max u_k u_g)) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      [LieRingModule g V] [LieModule k g V], IsNilpotent (LieModule.toEnd k g V a)) :
    (LieAlgebra.radical k g).mkQ a ∈ nilpotentSet k (g ⧸ LieAlgebra.radical k g) := by
  let R := LieAlgebra.radical k g
  let h := g ⧸ R
  let _ := uliftAdLieRingModule (h := h)
  let _ := uliftAdLieModule (k := k) (h := h)
  obtain ⟨n, hn⟩ := isNilpotent_toEnd_mkQ_of_forall_isNilpotent R ha (ULift.{u_k} h)
  rw [mem_nilpotentSet]
  refine ⟨n, LinearMap.ext fun y => ?_⟩
  have hcomm : ∀ (m : ℕ) (z : h),
      ((LieModule.toEnd k h (ULift.{u_k} h) (R.mkQ a)) ^ m) (ULift.up z) =
        ULift.up (((LieAlgebra.ad k h (R.mkQ a)) ^ m) z) := by
    intro m; induction m with
    | zero => intro z; simp
    | succ m ih =>
      intro z; rw [pow_succ', mul_apply_eq_comp, ih z, pow_succ', mul_apply_eq_comp]; rfl
  have hpow := LinearMap.congr_fun hn (ULift.up y)
  rw [hcomm n y, LinearMap.zero_apply] at hpow
  exact congrArg ULift.down hpow

end Necessity

/-! ### Direction `(2) → (1)` of Theorem 1 -/

section Sufficiency

/-- For a finite-dimensional Lie algebra `g` over an algebraically closed field of characteristic
zero, if `a ∈ LieAlgebra.derivedSeries k g 1` and
`(LieAlgebra.radical k g).mkQ a ∈ nilpotentSet k (g ⧸ LieAlgebra.radical k g)`, then
`a = ⁅a, b⁆ + z` for some `b : g` and `z ∈ LieAlgebra.radical k g ⊓ LieAlgebra.derivedSeries k g 1`.
-/
theorem exists_lie_add_mem_radical_inf_derivedSeries
    {k : Type*} {g : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    [LieRing g] [LieAlgebra k g] [FiniteDimensional k g]
    {a : g} (ha_der : a ∈ LieAlgebra.derivedSeries k g 1)
    (ha_nil : (LieAlgebra.radical k g).mkQ a ∈ nilpotentSet k (g ⧸ LieAlgebra.radical k g)) :
    ∃ (b : g) (z : g), z ∈ LieAlgebra.radical k g ⊓ LieAlgebra.derivedSeries k g 1 ∧
      a = ⁅a, b⁆ + z := by
  let R := LieAlgebra.radical k g
  have : LieAlgebra.HasTrivialRadical k (g ⧸ R) :=
    LieAlgebra.hasTrivialRadical_quotient_radical k g
  have : LieAlgebra.IsKilling k (g ⧸ R) := inferInstance
  obtain ⟨b', hb'⟩ := mem_nilpotentSet_iff_exists_lie_eq.mp ha_nil
  obtain ⟨b, rfl⟩ := R.surjective_mkQ b'
  refine ⟨b, a - ⁅a, b⁆, ⟨?_, ?_⟩, (add_sub_cancel _ _).symm⟩
  · change a - ⁅a, b⁆ ∈ R
    rw [← LieIdeal.mkQ_eq_zero, map_sub, LieHom.map_lie, ← hb', sub_self]
  · exact (LieAlgebra.derivedSeries k g 1).sub_mem ha_der
      (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top a) (LieSubmodule.mem_top b))

/-- For a finite-dimensional Lie algebra `g` over an algebraically closed field of characteristic
zero, if `a ∈ LieAlgebra.derivedSeries k g 1` and
`(LieAlgebra.radical k g).mkQ a ∈ nilpotentSet k (g ⧸ LieAlgebra.radical k g)`, then `a` acts
nilpotently on every finite-dimensional irreducible `g`-module `W`. -/
theorem isNilpotent_toEnd_of_isIrreducible
    {k : Type*} {g : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    [LieRing g] [LieAlgebra k g] [FiniteDimensional k g]
    {a : g} (ha_der : a ∈ LieAlgebra.derivedSeries k g 1)
    (ha_nil : (LieAlgebra.radical k g).mkQ a ∈ nilpotentSet k (g ⧸ LieAlgebra.radical k g))
    (W : Type*) [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    [LieRingModule g W] [LieModule k g W] [LieModule.IsIrreducible k g W] :
    IsNilpotent (LieModule.toEnd k g W a) := by
  obtain ⟨b, z, hz, ha_eq⟩ := exists_lie_add_mem_radical_inf_derivedSeries ha_der ha_nil
  have hz0 : LieModule.toEnd k g W z = 0 :=
    toEnd_eq_zero_of_mem_radical_inf_derivedSeries (V := W) hz
  have hend : LieModule.toEnd k g W a =
      ⁅LieModule.toEnd k g W a, LieModule.toEnd k g W b⁆ := by
    conv_lhs => rw [ha_eq]
    rw [map_add, LieHom.map_lie, hz0, add_zero]
  exact (isNilpotent_end_iff_exists_lie_eq (LieModule.toEnd k g W a)).mpr
    ⟨LieModule.toEnd k g W b, hend⟩

private lemma isIrreducible_of_lieModuleEquiv
    {k : Type*} {g : Type*} [Field k] [LieRing g]
    {W₁ W₂ : Type*} [AddCommGroup W₁] [Module k W₁] [LieRingModule g W₁]
    [AddCommGroup W₂] [Module k W₂] [LieRingModule g W₂]
    (e : W₁ ≃ₗ⁅k,g⁆ W₂) (h₁ : LieModule.IsIrreducible k g W₁) :
    LieModule.IsIrreducible k g W₂ := by
  obtain ⟨w₁, w₂, hw⟩ := LieModule.nontrivial_of_isIrreducible k g W₁
  have : Nontrivial W₂ := ⟨⟨e w₁, e w₂, e.injective.ne hw⟩⟩
  refine LieModule.IsIrreducible.mk fun N hN => ?_
  let N₁ : LieSubmodule k g W₁ := N.comap (e : W₁ →ₗ⁅k,g⁆ W₂)
  have hN₁ : N₁ ≠ ⊥ := fun hbot => hN <| eq_bot_iff.mpr fun y hy => by
    have hy' : e.symm y ∈ N₁ := by change e (e.symm y) ∈ N; simpa using hy
    rw [hbot, LieSubmodule.mem_bot] at hy'; rw [LieSubmodule.mem_bot]
    simpa using congrArg e hy'
  have hN₁_top : N₁ = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top N₁).resolve_left hN₁
  refine eq_top_iff.mpr fun y _ => ?_
  have hy' : e.symm y ∈ N₁ := by rw [hN₁_top]; exact LieSubmodule.mem_top _
  change e (e.symm y) ∈ N at hy'; simpa using hy'

private noncomputable def quotientEquivOfSurjective
    {k : Type*} {g : Type*} [CommRing k] [LieRing g] [LieAlgebra k g]
    {W₁ W₂ : Type*} [AddCommGroup W₁] [Module k W₁] [LieRingModule g W₁] [LieModule k g W₁]
    [AddCommGroup W₂] [Module k W₂] [LieRingModule g W₂]
    (N : LieSubmodule k g W₁) (f : W₁ →ₗ⁅k,g⁆ W₂) (hker : N = f.ker)
    (hsurj : Function.Surjective f) :
    (W₁ ⧸ N) ≃ₗ⁅k,g⁆ W₂ :=
  let g0 : (W₁ ⧸ N) →ₗ⁅k,g⁆ W₂ :=
    { Submodule.liftQ N.toSubmodule (f : W₁ →ₗ[k] W₂) hker.le with
      map_lie' := fun {_ q} => by
        induction q using Quotient.inductionOn' with | _ w => exact f.map_lie _ w }
  have hbij : Function.Bijective g0 := by
    refine ⟨fun q₁ q₂ h => ?_, fun w₂ => ?_⟩
    · induction q₁ using Quotient.inductionOn' with
      | _ x₁ =>
        induction q₂ using Quotient.inductionOn' with
        | _ x₂ =>
          apply (Submodule.Quotient.eq N.toSubmodule).mpr
          have hsub : f (x₁ - x₂) = 0 := by rw [map_sub, sub_eq_zero]; exact h
          change x₁ - x₂ ∈ N
          rw [hker, LieModuleHom.mem_ker]
          exact hsub
    · obtain ⟨w₁, rfl⟩ := hsurj w₂
      exact ⟨LieSubmodule.Quotient.mk w₁, rfl⟩
  { LinearEquiv.ofBijective (g0 : (W₁ ⧸ N) →ₗ[k] W₂) hbij with
    map_lie' := fun {_ _} => g0.map_lie _ _ }

private lemma isIrreducible_quotient_bot_comap_top
    {k : Type*} {g : Type*} [Field k] [LieRing g] [LieAlgebra k g]
    (V : Type*) [AddCommGroup V] [Module k V] [LieRingModule g V] [LieModule k g V]
    [LieModule.IsIrreducible k g V] :
    LieModule.IsIrreducible k g
      ((⊤ : LieSubmodule k g V) ⧸
        (⊥ : LieSubmodule k g V).comap (⊤ : LieSubmodule k g V).incl) := by
  have hker : (⊥ : LieSubmodule k g V).comap (⊤ : LieSubmodule k g V).incl =
      (⊤ : LieSubmodule k g V).incl.ker := by ext x; simp
  exact isIrreducible_of_lieModuleEquiv
    (quotientEquivOfSurjective _ (⊤ : LieSubmodule k g V).incl hker
      fun v => ⟨⟨v, LieSubmodule.mem_top v⟩, rfl⟩).symm ‹_›

private lemma isIrreducible_quotient_map_incl
    {k : Type*} {g : Type*} [Field k] [LieRing g] [LieAlgebra k g]
    {V : Type*} [AddCommGroup V] [Module k V] [LieRingModule g V] [LieModule k g V]
    (U : LieSubmodule k g V) {A B : LieSubmodule k g U}
    (hirr : LieModule.IsIrreducible k g (B ⧸ A.comap B.incl)) :
    LieModule.IsIrreducible k g
      (B.map U.incl ⧸ (A.map U.incl).comap (B.map U.incl).incl) := by
  let gB : B →ₗ⁅k,g⁆ B.map U.incl :=
    { toFun := fun b => ⟨U.incl b.1, (LieSubmodule.mem_map _).mpr ⟨b.1, b.2, rfl⟩⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _)
      map_lie' := fun {_ _} => Subtype.ext (LieModuleHom.map_lie _ _ _) }
  let f0 : B →ₗ⁅k,g⁆ B.map U.incl ⧸ (A.map U.incl).comap (B.map U.incl).incl :=
    (LieSubmodule.Quotient.mk' _).comp gB
  have hker : A.comap B.incl = f0.ker := by
    ext b
    simp only [LieSubmodule.mem_comap, LieModuleHom.mem_ker]
    constructor
    · intro hb
      change LieSubmodule.Quotient.mk' _ (gB b) = 0
      rw [LieSubmodule.Quotient.mk_eq_zero]
      exact (LieSubmodule.mem_map _).mpr ⟨b.1, hb, rfl⟩
    · intro hb
      change LieSubmodule.Quotient.mk' _ (gB b) = 0 at hb
      rw [LieSubmodule.Quotient.mk_eq_zero] at hb
      obtain ⟨u, hu, heq⟩ := (LieSubmodule.mem_map _).mp hb
      have heq' : u = b.1 := U.injective_incl (heq : U.incl u = U.incl b.1)
      change b.1 ∈ A
      rw [← heq']
      exact hu
  have hsurj : Function.Surjective f0 := by
    intro q
    induction q using Quotient.inductionOn' with
    | _ y =>
      obtain ⟨u, hu, hy⟩ := (LieSubmodule.mem_map _).mp y.2
      have hy_eq : gB ⟨u, hu⟩ = y := Subtype.ext hy
      refine ⟨⟨u, hu⟩, ?_⟩
      change LieSubmodule.Quotient.mk' _ (gB ⟨u, hu⟩) = LieSubmodule.Quotient.mk' _ y
      rw [hy_eq]
  exact isIrreducible_of_lieModuleEquiv (quotientEquivOfSurjective _ f0 hker hsurj) hirr

private lemma isIrreducible_quotient_comap_mkQ
    {k : Type*} {g : Type*} [Field k] [LieRing g] [LieAlgebra k g]
    {V : Type*} [AddCommGroup V] [Module k V] [LieRingModule g V] [LieModule k g V]
    (U : LieSubmodule k g V) {A B : LieSubmodule k g (V ⧸ U)}
    (hirr : LieModule.IsIrreducible k g (B ⧸ A.comap B.incl)) :
    LieModule.IsIrreducible k g
      (B.comap (LieSubmodule.Quotient.mk' U) ⧸
        (A.comap (LieSubmodule.Quotient.mk' U)).comap
          (B.comap (LieSubmodule.Quotient.mk' U)).incl) := by
  let π := LieSubmodule.Quotient.mk' U
  let gB : B.comap π →ₗ⁅k,g⁆ B :=
    { toFun := fun x => ⟨π x.1, x.2⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _)
      map_lie' := fun {_ _} => Subtype.ext (LieModuleHom.map_lie _ _ _) }
  let f0 : B.comap π →ₗ⁅k,g⁆ B ⧸ A.comap B.incl := (LieSubmodule.Quotient.mk' _).comp gB
  have hker : (A.comap π).comap (B.comap π).incl = f0.ker := by
    ext x
    simp [f0, gB, LieModuleHom.mem_ker]
  have hsurj : Function.Surjective f0 := by
    intro q
    induction q using Quotient.inductionOn' with
    | _ b =>
      obtain ⟨v, hv⟩ := LieSubmodule.Quotient.surjective_mk' U b.1
      have hvb : v ∈ B.comap π := by rw [LieSubmodule.mem_comap, hv]; exact b.2
      have hgb : gB ⟨v, hvb⟩ = b := Subtype.ext hv
      refine ⟨⟨v, hvb⟩, ?_⟩
      change LieSubmodule.Quotient.mk' _ (gB ⟨v, hvb⟩) = LieSubmodule.Quotient.mk' _ b
      rw [hgb]
  exact isIrreducible_of_lieModuleEquiv (quotientEquivOfSurjective _ f0 hker hsurj).symm hirr

private lemma exists_proper_lieSubmodule_finrank_lt
    {k : Type*} {g : Type*} [Field k] [LieRing g]
    {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [LieRingModule g V]
    [Nontrivial V] (hirr : ¬ LieModule.IsIrreducible k g V) :
    ∃ U : LieSubmodule k g V,
      U.toSubmodule ≠ ⊤ ∧
      Module.finrank k U < Module.finrank k V ∧
        Module.finrank k (V ⧸ U) < Module.finrank k V := by
  have hex : ∃ U : LieSubmodule k g V, U ≠ ⊥ ∧ U ≠ ⊤ := by
    by_contra hall; push Not at hall; exact hirr (LieModule.IsIrreducible.mk hall)
  obtain ⟨U, hU_bot, hU_top⟩ := hex
  have hU_nt : Nontrivial U := (LieSubmodule.nontrivial_iff_ne_bot k g V).mpr hU_bot
  have hU_pos : 0 < Module.finrank k U := Module.finrank_pos
  have hU_ne_top : U.toSubmodule ≠ ⊤ := fun h => hU_top (LieSubmodule.toSubmodule_injective h)
  have hU_lt : Module.finrank k U < Module.finrank k V := Submodule.finrank_lt hU_ne_top
  have hQ_sum : Module.finrank k (V ⧸ U) + Module.finrank k U = Module.finrank k V :=
    Submodule.finrank_quotient_add_finrank U.toSubmodule
  exact ⟨U, hU_ne_top, hU_lt, by omega⟩

/-- Every finite-dimensional `g`-module `V` admits a finite composition series of `g`-Lie
submodules `⊥ = V₀ < V₁ < ... < V_m = ⊤` whose successive quotients are irreducible. -/
theorem exists_compositionSeries_lieSubmodule
    {k : Type*} {g : Type*} [Field k] [LieRing g] [LieAlgebra k g]
    (V : Type u_v) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [LieRingModule g V] [LieModule k g V] :
    ∃ (m : ℕ) (c : Fin (m + 1) → LieSubmodule k g V),
      c 0 = ⊥ ∧ c (Fin.last m) = ⊤ ∧ StrictMono c ∧
        ∀ i : Fin m,
          LieModule.IsIrreducible k g
            (c i.succ ⧸ (c i.castSucc).comap (c i.succ).incl) := by
  suffices h : ∀ (n : ℕ) (V : Type u_v) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      [LieRingModule g V] [LieModule k g V], Module.finrank k V = n →
      ∃ (m : ℕ) (c : Fin (m + 1) → LieSubmodule k g V),
        c 0 = ⊥ ∧ c (Fin.last m) = ⊤ ∧ StrictMono c ∧
          ∀ i : Fin m,
            LieModule.IsIrreducible k g
              (c i.succ ⧸ (c i.castSucc).comap (c i.succ).incl) from
    h (Module.finrank k V) V rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ _ _ _ hfin
    rcases subsingleton_or_nontrivial V with hsub | hnt
    · exact ⟨0, fun _ => ⊥, rfl, Subsingleton.elim _ _,
        fun i j hij => absurd hij (by omega), fun i => Fin.elim0 i⟩
    · by_cases hirr : LieModule.IsIrreducible k g V
      · refine ⟨1, ![⊥, ⊤], rfl, rfl, ?_, ?_⟩
        · rw [Fin.strictMono_iff_lt_succ]; intro i; fin_cases i; exact bot_lt_top
        · intro i; fin_cases i; exact isIrreducible_quotient_bot_comap_top V
      · obtain ⟨U, hU_ne_top, hU_lt, hQ_lt⟩ := exists_proper_lieSubmodule_finrank_lt hirr
        obtain ⟨m₁, c₁, hc₁0, hc₁top, hc₁mono, hc₁irr⟩ := ih _ (hfin ▸ hU_lt) U rfl
        obtain ⟨m₂, c₂, hc₂0, hc₂top, hc₂mono, hc₂irr⟩ := ih _ (hfin ▸ hQ_lt) (V ⧸ U) rfl
        let π := LieSubmodule.Quotient.mk' U
        let c : Fin (m₁ + m₂ + 1) → LieSubmodule k g V := fun i =>
          if i.1 ≤ m₁ then (c₁ ⟨min i.1 m₁, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩).map U.incl
          else (c₂ ⟨i.1 - m₁, by omega⟩).comap π
        have h_glue : (c₂ 0).comap π = U := by rw [hc₂0]; ext v; simp [π]
        have h_top1 : (c₁ (Fin.last m₁)).map U.incl = U := by rw [hc₁top]; ext v; simp
        have hm₂_pos : 0 < m₂ := by
          by_contra hm₂0
          have hm₂_eq : m₂ = 0 := by omega
          subst hm₂_eq
          have hbot_eq_top : (⊥ : LieSubmodule k g (V ⧸ U)) = ⊤ := hc₂0.symm.trans hc₂top
          have hU_eq_top : U = ⊤ := by rw [← h_glue, hc₂0, hbot_eq_top]; ext v; simp
          exact hU_ne_top (congrArg LieSubmodule.toSubmodule hU_eq_top)
        have hstep : ∀ i : Fin (m₁ + m₂),
            c i.castSucc ≤ c i.succ ∧
              LieModule.IsIrreducible k g
                (c i.succ ⧸ (c i.castSucc).comap (c i.succ).incl) := by
          intro i
          by_cases hi1 : i.1 < m₁
          · have h1 : i.castSucc.1 ≤ m₁ := by simp; omega
            have h2 : i.succ.1 ≤ m₁ := by simp; omega
            let j : Fin m₁ := ⟨i.1, hi1⟩
            have hc1 : c i.castSucc = (c₁ j.castSucc).map U.incl := by
              simp only [c, h1, ↓reduceIte]; congr 2; ext; simp [j]; omega
            have hc2 : c i.succ = (c₁ j.succ).map U.incl := by
              simp only [c, h2, ↓reduceIte]; congr 2; ext; simp [j]; omega
            rw [hc1, hc2]
            exact ⟨LieSubmodule.map_mono (hc₁mono j.castSucc_lt_succ).le,
              isIrreducible_quotient_map_incl U (hc₁irr j)⟩
          · have h2 : ¬ (i.succ.1 ≤ m₁) := by simp; omega
            let j : Fin m₂ := ⟨i.1 - m₁, by omega⟩
            have hc1 : c i.castSucc = (c₂ j.castSucc).comap π := by
              by_cases hi_eq : i.1 = m₁
              · have h1 : i.castSucc.1 ≤ m₁ := by simp; omega
                have hj0 : j.castSucc = 0 := by ext; simp [j, hi_eq]
                simp only [c, h1, ↓reduceIte]
                have hlast1 : (⟨min i.castSucc.1 m₁,
                    Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin (m₁ + 1)) =
                    Fin.last m₁ := by ext; simp [hi_eq]
                rw [hlast1, h_top1, hj0, h_glue]
              · have h1 : ¬ (i.castSucc.1 ≤ m₁) := by simp; omega
                simp only [c, h1, ↓reduceIte]; congr 2
            have hc2 : c i.succ = (c₂ j.succ).comap π := by
              simp only [c, h2, ↓reduceIte]; congr 2; ext; simp [j]; omega
            rw [hc1, hc2]
            exact ⟨fun _ h => (hc₂mono j.castSucc_lt_succ).le h,
              isIrreducible_quotient_comap_mkQ U (hc₂irr j)⟩
        refine ⟨m₁ + m₂, c, ?_, ?_, ?_, fun i => (hstep i).2⟩
        · simp only [c, Fin.val_zero, zero_le, ↓reduceIte]
          change (c₁ 0).map U.incl = ⊥; rw [hc₁0, LieSubmodule.map_bot]
        · have hnot : ¬ (m₁ + m₂ ≤ m₁) := by omega
          simp only [c, Fin.val_last, hnot, ↓reduceIte]
          have hlast : (⟨m₁ + m₂ - m₁, by omega⟩ : Fin (m₂ + 1)) = Fin.last m₂ := by ext; simp
          rw [hlast, hc₂top]; ext v; simp
        · rw [Fin.strictMono_iff_lt_succ]
          intro i
          refine lt_of_le_of_ne (hstep i).1 fun heq => ?_
          have hirrQ := (hstep i).2
          obtain ⟨q₁, q₂, hne⟩ := @LieModule.nontrivial_of_isIrreducible k g _ _ _ _ _ _ hirrQ
          apply hne
          induction q₁ using Quotient.inductionOn' with
          | _ x₁ =>
            induction q₂ using Quotient.inductionOn' with
            | _ x₂ =>
              apply (Submodule.Quotient.eq _).mpr
              change (x₁ - x₂ : V) ∈ c i.castSucc; rw [heq]; exact (x₁ - x₂).2

private lemma isNilpotent_toEnd_of_submodule_and_quotient
    {k : Type*} {g : Type*} [CommRing k] [LieRing g] [LieAlgebra k g]
    {V : Type*} [AddCommGroup V] [Module k V] [LieRingModule g V] [LieModule k g V]
    (U : LieSubmodule k g V) (a : g)
    (hU : IsNilpotent (LieModule.toEnd k g U a))
    (hQ : IsNilpotent (LieModule.toEnd k g (V ⧸ U) a)) :
    IsNilpotent (LieModule.toEnd k g V a) := by
  obtain ⟨n₁, hn₁⟩ := hU
  obtain ⟨n₂, hn₂⟩ := hQ
  have hcommU : ∀ (m : ℕ) (u : U),
      ((LieModule.toEnd k g V a) ^ m) (u : V) = (((LieModule.toEnd k g U a) ^ m) u : V) := by
    intro m; induction m with
    | zero => intro u; simp
    | succ m ih =>
      intro u
      rw [pow_succ', mul_apply_eq_comp, ih u, pow_succ', mul_apply_eq_comp]
      rfl
  have hcommQ : ∀ (m : ℕ) (v : V),
      LieSubmodule.Quotient.mk' U (((LieModule.toEnd k g V a) ^ m) v) =
        ((LieModule.toEnd k g (V ⧸ U) a) ^ m) (LieSubmodule.Quotient.mk' U v) := by
    intro m; induction m with
    | zero => intro v; simp
    | succ m ih =>
      intro v
      have h1 : ((LieModule.toEnd k g V a) ^ (m + 1)) v =
          (LieModule.toEnd k g V a) (((LieModule.toEnd k g V a) ^ m) v) := by
        rw [pow_succ', mul_apply_eq_comp]
      have h2 : ((LieModule.toEnd k g (V ⧸ U) a) ^ (m + 1)) (LieSubmodule.Quotient.mk' U v) =
          (LieModule.toEnd k g (V ⧸ U) a)
            (((LieModule.toEnd k g (V ⧸ U) a) ^ m) (LieSubmodule.Quotient.mk' U v)) := by
        rw [pow_succ', mul_apply_eq_comp]
      rw [h1, h2, ← ih v]; rfl
  refine ⟨n₁ + n₂, LinearMap.ext fun v => ?_⟩
  have hmemU : ((LieModule.toEnd k g V a) ^ n₂) v ∈ U := by
    rw [← LieSubmodule.Quotient.mk_eq_zero, hcommQ n₂ v, hn₂, LinearMap.zero_apply]
  let u : U := ⟨((LieModule.toEnd k g V a) ^ n₂) v, hmemU⟩
  rw [pow_add, mul_apply_eq_comp]
  change ((LieModule.toEnd k g V a) ^ n₁) (u : V) = 0
  rw [hcommU n₁ u, hn₁, LinearMap.zero_apply, ZeroMemClass.coe_zero]

private lemma isNilpotent_toEnd_of_lieModuleEquiv
    {k : Type*} {g : Type*} [CommRing k] [LieRing g] [LieAlgebra k g]
    {W₁ W₂ : Type*} [AddCommGroup W₁] [Module k W₁] [LieRingModule g W₁] [LieModule k g W₁]
    [AddCommGroup W₂] [Module k W₂] [LieRingModule g W₂] [LieModule k g W₂]
    (e : W₁ ≃ₗ⁅k,g⁆ W₂) (a : g) (h₁ : IsNilpotent (LieModule.toEnd k g W₁ a)) :
    IsNilpotent (LieModule.toEnd k g W₂ a) := by
  obtain ⟨n, hn⟩ := h₁
  have hcomm : ∀ (m : ℕ) (w : W₁),
      ((LieModule.toEnd k g W₂ a) ^ m) (e w) = e (((LieModule.toEnd k g W₁ a) ^ m) w) := by
    intro m; induction m with
    | zero => intro w; simp
    | succ m ih =>
      intro w
      rw [pow_succ', mul_apply_eq_comp, ih w, pow_succ', mul_apply_eq_comp]
      exact (e.map_lie a _).symm
  refine ⟨n, LinearMap.ext fun w => ?_⟩
  rw [← e.apply_symm_apply w, hcomm n (e.symm w), hn, LinearMap.zero_apply, map_zero,
    LinearMap.zero_apply]

/-- If an element `a` of a Lie algebra `g` over a field `k` acts nilpotently on every
finite-dimensional irreducible `g`-module in `Type u_v`, then `a` acts nilpotently on every
finite-dimensional `g`-module `V : Type u_v`. -/
theorem isNilpotent_toEnd_of_forall_isIrreducible
    {k : Type*} {g : Type*} [Field k] [LieRing g] [LieAlgebra k g]
    {a : g} (V : Type u_v) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [LieRingModule g V] [LieModule k g V]
    (hirr : ∀ (W : Type u_v) [AddCommGroup W] [Module k W] [FiniteDimensional k W]
      [LieRingModule g W] [LieModule k g W] [LieModule.IsIrreducible k g W],
      IsNilpotent (LieModule.toEnd k g W a)) :
    IsNilpotent (LieModule.toEnd k g V a) := by
  obtain ⟨m, c, hc0, hctop, hcmono, hcirr⟩ :=
    exists_compositionSeries_lieSubmodule (k := k) (g := g) V
  have hstep : ∀ j : ℕ, (hj : j ≤ m) →
      IsNilpotent (LieModule.toEnd k g (c ⟨j, Nat.lt_succ_of_le hj⟩) a) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨1, LinearMap.ext fun x => Subtype.ext ?_⟩
      have hx : ((LieModule.toEnd k g (c ⟨0, Nat.lt_succ_of_le (Nat.zero_le m)⟩) a ^ 1) x).1 ∈
          (⊥ : LieSubmodule k g V) := hc0 ▸ ((LieModule.toEnd k g _ a ^ 1) x).2
      rw [LinearMap.zero_apply, ZeroMemClass.coe_zero]
      rwa [LieSubmodule.mem_bot] at hx
    | succ j ih =>
      intro hj
      let i : Fin m := ⟨j, Nat.lt_of_succ_le hj⟩
      have hle : c i.castSucc ≤ c i.succ := (hcmono i.castSucc_lt_succ).le
      let U : LieSubmodule k g (c i.succ) := (c i.castSucc).comap (c i.succ).incl
      have hU_equiv : c i.castSucc ≃ₗ⁅k,g⁆ U :=
        { toFun := fun x => ⟨⟨x.1, hle x.2⟩, x.2⟩
          invFun := fun y => ⟨y.1.1, y.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          map_lie' := fun {_ _} => rfl
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have hU_nil : IsNilpotent (LieModule.toEnd k g U a) :=
        isNilpotent_toEnd_of_lieModuleEquiv hU_equiv a (ih (Nat.le_of_succ_le hj))
      have hQ_nil : IsNilpotent (LieModule.toEnd k g (c i.succ ⧸ U) a) :=
        @hirr (c i.succ ⧸ U) _ _ _ _ _ (hcirr i)
      exact isNilpotent_toEnd_of_submodule_and_quotient U a hU_nil hQ_nil
  have htop_nil : IsNilpotent (LieModule.toEnd k g (c (Fin.last m)) a) := hstep m le_rfl
  let eTop : c (Fin.last m) ≃ₗ⁅k,g⁆ V :=
    { toFun := fun x => x.1
      invFun := fun v => ⟨v, by rw [hctop]; exact LieSubmodule.mem_top v⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      map_lie' := fun {_ _} => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact isNilpotent_toEnd_of_lieModuleEquiv eTop a htop_nil

/-- For a finite-dimensional Lie algebra `g` over an algebraically closed field of characteristic
zero, if `a ∈ LieAlgebra.derivedSeries k g 1` and
`(LieAlgebra.radical k g).mkQ a ∈ nilpotentSet k (g ⧸ LieAlgebra.radical k g)`, then `a` acts
nilpotently on every finite-dimensional `g`-module `V` in any universe. -/
theorem isNilpotent_toEnd_of_mem_derivedSeries_and_quotientRadical
    {k : Type*} {g : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    [LieRing g] [LieAlgebra k g] [FiniteDimensional k g]
    {a : g} (ha_der : a ∈ LieAlgebra.derivedSeries k g 1)
    (ha_nil : (LieAlgebra.radical k g).mkQ a ∈ nilpotentSet k (g ⧸ LieAlgebra.radical k g))
    (V : Type*) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [LieRingModule g V] [LieModule k g V] :
    IsNilpotent (LieModule.toEnd k g V a) :=
  isNilpotent_toEnd_of_forall_isIrreducible V fun W _ _ _ _ _ _ =>
    isNilpotent_toEnd_of_isIrreducible ha_der ha_nil W

end Sufficiency

/-! ### Main characterization -/

section MainTheorem

/-- Let `g` be a finite-dimensional Lie algebra over an algebraically closed field `k` of
characteristic zero, and let `a : g`. Then `a` acts nilpotently on every finite-dimensional
`g`-module in `Type (max u_k u_g)` if and only if `a ∈ LieAlgebra.derivedSeries k g 1` and
`(LieAlgebra.radical k g).mkQ a ∈ nilpotentSet k (g ⧸ LieAlgebra.radical k g)`. -/
theorem forall_isNilpotent_toEnd_iff_mem_derivedSeries_and_quotientRadical
    {k : Type u_k} {g : Type u_g} [Field k] [CharZero k] [IsAlgClosed k]
    [LieRing g] [LieAlgebra k g] [FiniteDimensional k g] (a : g) :
    (∀ (V : Type (max u_k u_g)) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      [LieRingModule g V] [LieModule k g V], IsNilpotent (LieModule.toEnd k g V a)) ↔
      a ∈ LieAlgebra.derivedSeries k g 1 ∧
        (LieAlgebra.radical k g).mkQ a ∈ nilpotentSet k (g ⧸ LieAlgebra.radical k g) :=
  ⟨fun h => ⟨mem_derivedSeries_one_of_forall_isNilpotent h,
    quotientRadical_mem_nilpotentSet_of_forall_isNilpotent h⟩,
   fun ⟨h1, h2⟩ V _ _ _ _ _ =>
    isNilpotent_toEnd_of_mem_derivedSeries_and_quotientRadical h1 h2 V⟩

end MainTheorem

/-! ### Non-vacuity and sharpness checks on `gl_2(k)` -/

section GlTwoChecks

/-- Over an algebraically closed field `k` of characteristic zero, the strictly upper-triangular
matrix unit `E_{0,1}` in `gl_2(k)` lies in `[gl_2(k), gl_2(k)]`, projects into
`nilpotentSet k (gl_2(k) ⧸ rad gl_2(k))`, and acts nilpotently on every finite-dimensional
`gl_2(k)`-module. -/
theorem glTwo_single_zero_one_mem_and_nilpotent
    {k : Type*} [Field k] [CharZero k] [IsAlgClosed k] :
    let g := Matrix (Fin 2) (Fin 2) k
    let e : g := Matrix.single (0 : Fin 2) 1 (1 : k)
    e ∈ LieAlgebra.derivedSeries k g 1 ∧
      (LieAlgebra.radical k g).mkQ e ∈ nilpotentSet k (g ⧸ LieAlgebra.radical k g) ∧
      ∀ (V : Type*) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
        [LieRingModule g V] [LieModule k g V], IsNilpotent (LieModule.toEnd k g V e) := by
  intro g e
  have hder : e ∈ LieAlgebra.derivedSeries k g 1 := by
    rw [TauCeti.derivedSeries_one_eq_slIdeal k (Fin 2), TauCeti.mem_slIdeal_iff]
    simp [e, Matrix.trace]
  have hnil_mat : IsNilpotent e := by
    refine ⟨2, ?_⟩
    rw [sq]
    change Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : k) *
      Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : k) = 0
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  have hnil_quot : (LieAlgebra.radical k g).mkQ e ∈
      nilpotentSet k (g ⧸ LieAlgebra.radical k g) := by
    rw [mem_nilpotentSet]
    obtain ⟨n, hn⟩ := LieAlgebra.ad_nilpotent_of_nilpotent (R := k) hnil_mat
    refine ⟨n, LinearMap.ext fun y => ?_⟩
    obtain ⟨x, rfl⟩ := (LieAlgebra.radical k g).surjective_mkQ y
    have hcomm : ∀ (m : ℕ) (z : g),
        ((LieAlgebra.ad k (g ⧸ LieAlgebra.radical k g)
          ((LieAlgebra.radical k g).mkQ e)) ^ m) ((LieAlgebra.radical k g).mkQ z) =
          (LieAlgebra.radical k g).mkQ (((LieAlgebra.ad k g e) ^ m) z) := by
      intro m; induction m with
      | zero => intro z; simp
      | succ m ih =>
        intro z; rw [pow_succ', mul_apply_eq_comp, ih z, pow_succ', mul_apply_eq_comp]; simp
    rw [hcomm n x, LinearMap.congr_fun hn x, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]
  exact ⟨hder, hnil_quot, fun V _ _ _ _ _ =>
    isNilpotent_toEnd_of_mem_derivedSeries_and_quotientRadical hder hnil_quot V⟩

/-- Over a field `k` of characteristic zero, the identity matrix in `gl_2(k)` projects to
`0 ∈ nilpotentSet k (gl_2(k) ⧸ rad gl_2(k))`, yet does not lie in `[gl_2(k), gl_2(k)]` and does
not act nilpotently on `Fin 2 → k`. -/
theorem glTwo_one_quotientRadical_mem_nilpotentSet_and_not_isNilpotent
    {k : Type*} [Field k] [CharZero k] :
    let g := Matrix (Fin 2) (Fin 2) k
    (LieAlgebra.radical k g).mkQ (1 : g) = 0 ∧
      (LieAlgebra.radical k g).mkQ (1 : g) ∈ nilpotentSet k (g ⧸ LieAlgebra.radical k g) ∧
      (1 : g) ∉ LieAlgebra.derivedSeries k g 1 ∧
      ¬ IsNilpotent (LieModule.toEnd k g (Fin 2 → k) (1 : g)) := by
  intro g
  have hmk : (LieAlgebra.radical k g).mkQ (1 : g) = 0 := by
    rw [LieIdeal.mkQ_eq_zero, TauCeti.radical_matrix_eq_center (two_ne_zero : (2 : k) ≠ 0)]
    exact TauCeti.one_mem_center_matrix k (Fin 2)
  have hnil : (LieAlgebra.radical k g).mkQ (1 : g) ∈
      nilpotentSet k (g ⧸ LieAlgebra.radical k g) := by
    rw [hmk, mem_nilpotentSet, map_zero]; exact IsNilpotent.zero
  have hnot_der : (1 : g) ∉ LieAlgebra.derivedSeries k g 1 := by
    rw [TauCeti.derivedSeries_one_eq_slIdeal k (Fin 2), TauCeti.mem_slIdeal_iff]
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
    change ¬ ((1 : k) + 1 = 0); rw [one_add_one_eq_two]; exact two_ne_zero
  have hnot_nil : ¬ IsNilpotent (LieModule.toEnd k g (Fin 2 → k) (1 : g)) := by
    rintro ⟨n, hn⟩
    have hpow : ∀ m : ℕ,
        ((LieModule.toEnd k g (Fin 2 → k) (1 : g)) ^ m) (fun _ : Fin 2 => (1 : k)) =
          fun _ : Fin 2 => (1 : k) := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', mul_apply_eq_comp, ih]
        change Matrix.mulVec (1 : Matrix (Fin 2) (Fin 2) k) (fun _ : Fin 2 => (1 : k)) = _
        rw [Matrix.one_mulVec]
    have h0 := congrFun (LinearMap.congr_fun hn (fun _ : Fin 2 => (1 : k))) 0
    rw [hpow n, LinearMap.zero_apply, Pi.zero_apply] at h0
    exact one_ne_zero h0
  exact ⟨hmk, hnil, hnot_der, hnot_nil⟩

/-- Over an algebraically closed field `k` of characteristic zero, the diagonal traceless matrix
`E_{0,0} - E_{1,1}` in `gl_2(k)` lies in `[gl_2(k), gl_2(k)]`, yet its image in
`gl_2(k) ⧸ rad gl_2(k)` is not in `nilpotentSet` and it does not act nilpotently on `Fin 2 → k`. -/
theorem glTwo_diag_mem_derivedSeries_and_not_isNilpotent
    {k : Type*} [Field k] [CharZero k] [IsAlgClosed k] :
    let g := Matrix (Fin 2) (Fin 2) k
    let h : g := Matrix.single (0 : Fin 2) 0 (1 : k) - Matrix.single 1 1 1
    h ∈ LieAlgebra.derivedSeries k g 1 ∧
      (LieAlgebra.radical k g).mkQ h ∉ nilpotentSet k (g ⧸ LieAlgebra.radical k g) ∧
      ¬ IsNilpotent (LieModule.toEnd k g (Fin 2 → k) h) := by
  intro g h
  have hder : h ∈ LieAlgebra.derivedSeries k g 1 := by
    rw [TauCeti.derivedSeries_one_eq_slIdeal k (Fin 2), TauCeti.mem_slIdeal_iff]
    simp only [h, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
    change ((1 : k) - 0) + (0 - 1) = 0; ring
  have hnot_nil : ¬ IsNilpotent (LieModule.toEnd k g (Fin 2 → k) h) := by
    rintro ⟨n, hn⟩
    let v0 : Fin 2 → k := Pi.single (0 : Fin 2) (1 : k)
    have hhv0 : LieModule.toEnd k g (Fin 2 → k) h v0 = v0 := by
      change Matrix.mulVec (Matrix.single (0 : Fin 2) 0 (1 : k) - Matrix.single 1 1 1) v0 = v0
      ext i; fin_cases i <;> simp [v0, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hpow : ∀ m : ℕ, ((LieModule.toEnd k g (Fin 2 → k) h) ^ m) v0 = v0 := by
      intro m; induction m with
      | zero => simp
      | succ m ih => rw [pow_succ', mul_apply_eq_comp, ih, hhv0]
    have h0 := congrFun (LinearMap.congr_fun hn v0) 0
    rw [hpow n, LinearMap.zero_apply, Pi.zero_apply] at h0
    simp [v0] at h0
  exact ⟨hder, fun hnil => hnot_nil
    (isNilpotent_toEnd_of_mem_derivedSeries_and_quotientRadical hder hnil (Fin 2 → k)), hnot_nil⟩

end GlTwoChecks

end Papers.arxiv_2209_13309
