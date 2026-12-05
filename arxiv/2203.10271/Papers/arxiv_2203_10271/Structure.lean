module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir V Gorbatsevich, "On maximal
   extensions of nilpotent Lie algebras", arXiv:2203.10271, https://arxiv.org/abs/2203.10271.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Derivation.Basic
public import Mathlib.Algebra.Lie.Nilpotent
public import Mathlib.Algebra.Lie.Prod
public import Mathlib.Algebra.Lie.Quotient
public import Mathlib.Algebra.Lie.Semisimple.Defs
public import Mathlib.Algebra.Lie.Solvable
public import Papers.arxiv_2203_10271.Defs
public import TauCeti.Algebra.Lie.Nilradical

import Mathlib.Algebra.Lie.Engel
import Mathlib.Algebra.Lie.IdealOperations
import Mathlib.Algebra.Lie.LieTheorem
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.Semisimple.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.JordanChevalley
import TauCeti.Algebra.Lie.BaseChange.Radical
import TauCeti.Algebra.Lie.Basic
import TauCeti.Algebra.Lie.Derivation.BaseChange
import TauCeti.Algebra.Lie.Derivation.JordanChevalley
import TauCeti.Algebra.Lie.HighestWeight.CompleteReducibility
import TauCeti.Algebra.Lie.LeviDecomposition.Solvable
import TauCeti.Algebra.Lie.LowerCentralSeries
import TauCeti.Algebra.Lie.NilpotentExtension
import TauCeti.Algebra.Lie.Reductive.Basic
import TauCeti.Algebra.Lie.SemiDirect.Basic
import TauCeti.Algebra.Lie.Solvable.Basic
import TauCeti.Algebra.Lie.Solvable.Derived

/-!
# Structural Results on Nilradicals, Products, and Characteristic Nilpotency

This module establishes the foundational Lie-algebraic structure theorems used throughout
V. V. Gorbatsevich, *On maximal extensions of nilpotent Lie algebras* (`arXiv:2203.10271v1`).

## Main results

* `Papers.arxiv_2203_10271.lie_radical_le_nilradical`: over a field of characteristic zero,
  `⁅⊤, radical K L⁆ ≤ nilradical K L` for every finite-dimensional Lie algebra `L`.
* `Papers.arxiv_2203_10271.hasCentralRadical_quotient_nilradical`: `L ⧸ nilradical K L` is
  reductive (`LieAlgebra.HasCentralRadical`).
* `Papers.arxiv_2203_10271.mem_nilradical_iff_mem_radical_and_isNilpotent_ad`: an element lies
  in `nilradical K L` if and only if it lies in `radical K L` and has nilpotent adjoint action.
* `Papers.arxiv_2203_10271.derivation_mem_nilradical_of_mem`: every derivation of `L` preserves
  `nilradical K L`.
* `Papers.arxiv_2203_10271.nilradicalProdEquiv`,
  `Papers.arxiv_2203_10271.isNilradicalExtension_prod_of_hasTrivialRadical`, and
  `Papers.arxiv_2203_10271.isNilradicalExtension_prod_isSemisimple`: taking the direct product
  with a Lie algebra having trivial radical preserves the nilradical up to isomorphism.
* `Papers.arxiv_2203_10271.lieSpan_eq_top_of_sup_derivedSeries_eq_top`: any subspace
  supplementing `[N, N]` in a nilpotent Lie algebra `N` generates `N`.
* `Papers.arxiv_2203_10271.equiv_of_isSolvableExtension_of_isCharacteristicallyNilpotent`: a
  characteristically nilpotent Lie algebra of dimension `≠ 1` admits no nontrivial solvable
  extensions, together with
  `Papers.arxiv_2203_10271.exists_nontrivial_solvableExtension_of_finrank_eq_one` and
  `Papers.arxiv_2203_10271.exists_nontrivial_solvableExtension_baseField` for the
  1-dimensional case.

## Source correspondence

* Section 1 of Gorbatsevich (`arXiv:2203.10271v1`): products with semisimple Lie algebras and
  characteristically nilpotent Lie algebras.
* Section 2 of Gorbatsevich (`arXiv:2203.10271v1`): reductivity of `L ⧸ N` and generation of
  nilpotent Lie algebras by subspaces supplementing `[N, N]`.

## Formalization Notes

* In Section 1 of `arXiv:2203.10271v1`, characteristically nilpotent Lie algebras are defined as
  those whose derivation Lie algebra is nilpotent, and it is stated that they admit no nontrivial
  solvable extensions. For the 1-dimensional abelian Lie algebra `K`, `LieDerivation K K K` is
  1-dimensional abelian (hence nilpotent), whereas the 2-dimensional non-abelian solvable Lie
  algebra is a nontrivial solvable extension (`exists_nontrivial_solvableExtension_baseField`).
  For all dimensions `≠ 1` (or whenever all derivations are nilpotent endomorphisms), the claim
  holds (`equiv_of_isSolvableExtension_of_isCharacteristicallyNilpotent`).
-/

public section

namespace Papers.arxiv_2203_10271

open LieAlgebra LieModule Module TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

/-! ### 1. Radical bracket, reductivity of `L ⧸ nilradical K L`, and nilradical characterization -/

section RadicalNilradical

private theorem isNilpotent_lie_radical_aux {K : Type u} [Field K] [CharZero K]
    [IsAlgClosed K] {L : Type v} [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    (d : ℕ) :
    ∀ (M : Type max u v) [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
      [FiniteDimensional K M], Module.finrank K M ≤ d →
      LieModule.IsNilpotent ↥(⁅(⊤ : LieIdeal K L), LieAlgebra.radical K L⁆) M := by
  induction d with
  | zero =>
    intro M _ _ _ _ _ hd
    have hsub : Subsingleton M := Module.finrank_zero_iff.mp (Nat.le_zero.mp hd)
    exact (LieModule.isNilpotent_iff K _ M).mpr ⟨0, Subsingleton.elim _ _⟩
  | succ d ih =>
    intro M _ _ _ _ _ hd
    by_cases hsub : Subsingleton M
    · exact (LieModule.isNilpotent_iff K _ M).mpr ⟨0, Subsingleton.elim _ _⟩
    have hnt : Nontrivial M := not_subsingleton_iff_nontrivial.mp hsub
    let R := LieAlgebra.radical K L
    have hRsol : LieAlgebra.IsSolvable R := LieAlgebra.radicalIsSolvable K L
    obtain ⟨χ, hχ⟩ := LieModule.exists_nontrivial_weightSpace_of_isSolvable K R M
    let W : LieSubmodule K L M := LieModule.weightSpaceOfIsLieTower K M χ
    let I : LieIdeal K L := ⁅(⊤ : LieIdeal K L), R⁆
    let W' : LieSubmodule K I M :=
      { W.toSubmodule with lie_mem := fun {x m} hm ↦ W.lie_mem hm }
    have htriv : W' ≤ LieModule.maxTrivSubmodule K I M := by
      intro m hm
      rw [LieModule.mem_maxTrivSubmodule]
      rintro ⟨x, hx⟩
      change ⁅x, m⁆ = 0
      have hmW : m ∈ LieModule.weightSpace M χ := hm
      rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hx
      refine Submodule.span_induction (p := fun y _ ↦ ⁅y, m⁆ = 0) ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨z, -, r, hr, rfl⟩
        let rR : R := ⟨r, hr⟩
        have hrm : ⁅(rR : L), m⁆ = χ rR • m := (LieModule.mem_weightSpace χ m).mp hmW rR
        have hzmW : ⁅z, m⁆ ∈ W := W.lie_mem hm
        have hrzm : ⁅(rR : L), ⁅z, m⁆⁆ = χ rR • ⁅z, m⁆ :=
          (LieModule.mem_weightSpace χ ⁅z, m⁆).mp hzmW rR
        rw [lie_lie, hrm, lie_smul, hrzm, sub_self]
      · simp
      · intro a b _ _ ha hb
        rw [add_lie, ha, hb, add_zero]
      · intro t a _ ha
        rw [smul_lie, ha, smul_zero]
    have hWnt : Nontrivial W' := by
      obtain ⟨w, hw⟩ := exists_ne (0 : LieModule.weightSpace M χ)
      exact ⟨⟨⟨w.1, w.2⟩, 0, fun h ↦ hw (Subtype.ext (congrArg Subtype.val h))⟩⟩
    have hWpos : 0 < Module.finrank K W' := Module.finrank_pos
    have hadd : Module.finrank K (M ⧸ W) + Module.finrank K W' = Module.finrank K M :=
      Submodule.finrank_quotient_add_finrank W.toSubmodule
    have hquot : LieModule.IsNilpotent I (M ⧸ W) := ih (M ⧸ W) (by omega)
    exact LieModule.nilpotentOfNilpotentQuotient K I M htriv hquot

/-- Over a field of characteristic zero, the bracket of a finite-dimensional Lie algebra `L` with
its solvable radical lies in its nilradical. -/
theorem lie_radical_le_nilradical (K : Type u) (L : Type v) [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] :
    ⁅(⊤ : LieIdeal K L), LieAlgebra.radical K L⁆ ≤ TauCeti.LieAlgebra.nilradical K L := by
  let A := AlgebraicClosure K
  have hnil : LieModule.IsNilpotent
      ↥(⁅(⊤ : LieIdeal A (A ⊗[K] L)), LieAlgebra.radical A (A ⊗[K] L)⁆) (A ⊗[K] L) :=
    isNilpotent_lie_radical_aux (K := A) (L := A ⊗[K] L)
      (Module.finrank A (A ⊗[K] L)) (A ⊗[K] L) le_rfl
  refine LieIdeal.le_nilradical K L _ ((LieIdeal.isNilpotent_iff_isNilpotent_ambient _).mpr ?_)
  rw [LieModule.isNilpotent_iff_forall' (R := K)]
  rintro ⟨x, hx⟩
  have hxA : (1 : A) ⊗ₜ[K] x ∈
      ⁅(⊤ : LieIdeal A (A ⊗[K] L)), LieAlgebra.radical A (A ⊗[K] L)⁆ := by
    have hle : (⁅(⊤ : LieIdeal K L), LieAlgebra.radical K L⁆).baseChange A ≤
        ⁅(⊤ : LieIdeal A (A ⊗[K] L)), LieAlgebra.radical A (A ⊗[K] L)⁆ := by
      rw [LieSubmodule.lie_baseChange, LieSubmodule.baseChange_top]
      exact LieSubmodule.mono_lie le_rfl (LieAlgebra.baseChange_radical_le K L A)
    exact hle (Submodule.tmul_mem_baseChange_of_mem 1 hx)
  have hinj : Function.Injective (Module.End.baseChangeHom K A L) :=
    LinearMap.baseChangeHom_injective K L A
  have hact : LieModule.toEnd K
      ↥(⁅(⊤ : LieIdeal K L), LieAlgebra.radical K L⁆) L ⟨x, hx⟩ =
      LieModule.toEnd K L L x := rfl
  rw [hact, ← IsNilpotent.map_iff hinj]
  have hbase : Module.End.baseChangeHom K A L (LieModule.toEnd K L L x) =
      LieModule.toEnd A (A ⊗[K] L) (A ⊗[K] L) ((1 : A) ⊗ₜ[K] x) := by
    refine LinearMap.ext fun z ↦ ?_
    induction z using TensorProduct.inductionOn with
    | tmul a y =>
      change (LieModule.toEnd K L L x).baseChange A (a ⊗ₜ[K] y) =
        LieModule.toEnd A (A ⊗[K] L) (A ⊗[K] L) ((1 : A) ⊗ₜ[K] x) (a ⊗ₜ[K] y)
      rw [LinearMap.baseChange_tmul, LieModule.toEnd_apply_apply, LieModule.toEnd_apply_apply,
        LieAlgebra.ExtendScalars.bracket_tmul, one_mul]
    | add z₁ z₂ hz₁ hz₂ =>
      simp only [map_add, hz₁, hz₂]
  rw [hbase]
  exact (LieModule.isNilpotent_iff_forall' (R := A)).mp hnil ⟨_, hxA⟩

/-- For a finite-dimensional Lie algebra `L` over a field of characteristic zero, the quotient
`L ⧸ TauCeti.LieAlgebra.nilradical K L` has central radical (is reductive). -/
scoped instance hasCentralRadical_quotient_nilradical
    (K : Type u) (L : Type v) [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] :
    LieAlgebra.HasCentralRadical K (L ⧸ TauCeti.LieAlgebra.nilradical K L) := by
  let N := TauCeti.LieAlgebra.nilradical K L
  have hNsol : LieAlgebra.IsSolvable N :=
    LieAlgebra.le_solvable_ideal_solvable (TauCeti.LieAlgebra.nilradical_le_radical K L)
      (LieAlgebra.radicalIsSolvable K L)
  refine LieAlgebra.hasCentralRadical_of_radical_le K (L ⧸ N) ?_
  have hrad : (LieAlgebra.radical K L).map N.mkQ = LieAlgebra.radical K (L ⧸ N) :=
    LieIdeal.radical_map_eq N.mkQ N.surjective_mkQ (by rw [N.mkQ_ker]; exact hNsol)
  rw [← hrad]
  intro q hq
  obtain ⟨r, rfl⟩ := LieIdeal.mem_map_of_surjective N.surjective_mkQ hq
  refine (LieModule.mem_maxTrivSubmodule K (L ⧸ N) (L ⧸ N) (N.mkQ r)).2 fun y ↦ ?_
  obtain ⟨x, rfl⟩ := N.surjective_mkQ y
  rw [← N.mkQ.map_lie, LieIdeal.mkQ_eq_zero]
  exact lie_radical_le_nilradical K L
    (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) r.2)

/-- Over a field of characteristic zero, an element of a finite-dimensional Lie algebra `L` lies
in `nilradical K L` if and only if it lies in `radical K L` and its adjoint operator is
nilpotent. -/
theorem mem_nilradical_iff_mem_radical_and_isNilpotent_ad {K L : Type*} [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] (x : L) :
    x ∈ TauCeti.LieAlgebra.nilradical K L ↔
      x ∈ LieAlgebra.radical K L ∧ IsNilpotent (LieAlgebra.ad K L x) := by
  refine ⟨fun hx ↦ ⟨TauCeti.LieAlgebra.nilradical_le_radical K L hx,
    TauCeti.LieAlgebra.isNilpotent_ad_of_mem_nilradical hx⟩, ?_⟩
  rintro ⟨hxR, hxNil⟩
  let N := TauCeti.LieAlgebra.nilradical K L
  let J : LieIdeal K L :=
    { toSubmodule := (K ∙ x) ⊔ N.toSubmodule
      lie_mem := by
        intro y z hz
        obtain ⟨u, hu, n, hn, rfl⟩ := Submodule.mem_sup.mp hz
        obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hu
        rw [lie_add, lie_smul]
        have hyx : ⁅y, x⁆ ∈ N :=
          lie_radical_le_nilradical K L (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top y) hxR)
        exact Submodule.mem_sup_right (N.add_mem (N.smul_mem t hyx) (N.lie_mem hn)) }
  have hJmod : LieModule.IsNilpotent J L := by
    rw [LieModule.isNilpotent_iff_forall' (R := K)]
    rintro ⟨z, hz⟩
    have hto : LieModule.toEnd K J L ⟨z, hz⟩ = LieAlgebra.ad K L z :=
      LinearMap.ext fun _ ↦ rfl
    rw [hto]
    exact TauCeti.LieAlgebra.isNilpotent_ad_of_mem_span_singleton_sup_nilradical hxNil hz
  have hJ : LieRing.IsNilpotent J := (LieIdeal.isNilpotent_iff_isNilpotent_ambient J).mpr hJmod
  exact LieIdeal.le_nilradical K L J hJ
    (Submodule.mem_sup_left (Submodule.mem_span_singleton_self x))

end RadicalNilradical

/-! ### 2. Characteristic invariance of the nilradical under derivations -/

section DerivationInvariance

private theorem derivedSeries_one_lineHom_le {K L : Type*} [CommRing K]
    [LieRing L] [LieAlgebra K L] (D : LieDerivation K L L) :
    derivedSeries K (L ⋊⁅D.lineHom⁆ K) 1 ≤
      (LieAlgebra.SemiDirectSum.projr D.lineHom).ker := by
  rw [derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero,
    LieSubmodule.lie_le_iff]
  intro z _ w _
  rw [LieHom.mem_ker, LieHom.map_lie, Ring.lie_def, mul_comm, sub_self]

private theorem isSemisimple_of_lieEquiv {K A B : Type*} [CommRing K]
    [LieRing A] [LieAlgebra K A] [LieRing B] [LieAlgebra K B]
    (e : A ≃ₗ⁅K⁆ B) [LieAlgebra.IsSemisimple K A] :
    LieAlgebra.IsSemisimple K B := by
  let φ : LieIdeal K A ≃o LieIdeal K B :=
    { toFun := fun J ↦ J.map e.toLieHom
      invFun := fun J ↦ J.map e.symm.toLieHom
      left_inv := fun (J : LieIdeal K A) ↦ LieSubmodule.ext _ _ (fun x ↦ by
        constructor
        · intro hx
          obtain ⟨y, rfl⟩ := LieIdeal.mem_map_of_surjective e.symm.surjective hx
          obtain ⟨z, hyz⟩ := LieIdeal.mem_map_of_surjective e.surjective y.2
          have hzy : z.1 = e.symm y.1 := (LieEquiv.eq_symm_apply e).mpr hyz
          exact hzy ▸ z.2
        · intro hx
          have h := LieIdeal.mem_map (f := e.symm.toLieHom) (LieIdeal.mem_map (f := e.toLieHom) hx)
          rwa [LieEquiv.coe_toLieHom, LieEquiv.coe_toLieHom, e.symm_apply_apply] at h)
      right_inv := fun (J : LieIdeal K B) ↦ LieSubmodule.ext _ _ (fun y ↦ by
        constructor
        · intro hy
          obtain ⟨x, rfl⟩ := LieIdeal.mem_map_of_surjective e.surjective hy
          obtain ⟨z, hxy⟩ := LieIdeal.mem_map_of_surjective e.symm.surjective x.2
          have hzx : z.1 = e x.1 := (LieEquiv.eq_symm_apply e.symm).mpr hxy
          exact hzx ▸ z.2
        · intro hy
          have h := LieIdeal.mem_map (f := e.toLieHom) (LieIdeal.mem_map (f := e.symm.toLieHom) hy)
          rwa [LieEquiv.coe_toLieHom, LieEquiv.coe_toLieHom, e.apply_symm_apply] at h)
      map_rel_iff' := fun {J₁ J₂} ↦ by
        constructor
        · intro h x hx
          have hx' : e x ∈ J₂.map e.toLieHom := h (LieIdeal.mem_map hx)
          obtain ⟨y, hyx⟩ := LieIdeal.mem_map_of_surjective e.surjective hx'
          have hyx' : y.1 = e.symm (e x) := (LieEquiv.eq_symm_apply e).mpr hyx
          rw [e.symm_apply_apply] at hyx'
          exact hyx' ▸ y.2
        · exact fun h ↦ LieIdeal.map_mono h }
  have hatom : {J : LieIdeal K B | IsAtom J} = φ '' {J : LieIdeal K A | IsAtom J} := by
    ext J
    exact ⟨fun hJ ↦ ⟨φ.symm J, (φ.symm.isAtom_iff J).mpr hJ, φ.apply_symm_apply J⟩,
      by rintro ⟨J₀, hJ₀, rfl⟩; exact (φ.isAtom_iff J₀).mpr hJ₀⟩
  refine ⟨?_, ?_, ?_⟩
  · refine le_antisymm le_top ?_
    rw [← φ.map_top, ← LieAlgebra.IsSemisimple.sSup_atoms_eq_top (R := K) (L := A),
      ← φ.le_symm_apply]
    exact sSup_le fun J₀ hJ₀ ↦ (φ.le_symm_apply).mpr (le_sSup (hatom ▸ ⟨J₀, hJ₀, rfl⟩))
  · rw [hatom]
    rintro _ ⟨J₀, hJ₀, rfl⟩
    have hdisj := LieAlgebra.IsSemisimple.sSupIndep_isAtom hJ₀
    refine disjoint_iff.mpr (le_bot_iff.mp ?_)
    rw [← φ.map_bot, ← hdisj.eq_bot, φ.map_inf]
    refine inf_le_inf_left _ (sSup_le ?_)
    rintro _ ⟨⟨J₁, hJ₁, rfl⟩, hne⟩
    exact φ.monotone (le_sSup ⟨hJ₁, fun h ↦ hne (congrArg φ h)⟩)
  · intro J hJ hAb
    have hJ₀ : IsAtom (φ.symm J) := (φ.symm.isAtom_iff J).mpr hJ
    refine LieAlgebra.IsSemisimple.non_abelian_of_isAtom (φ.symm J) hJ₀ ?_
    have hEq : φ (φ.symm J) = J := φ.apply_symm_apply J
    let ψ₀ : φ.symm J ≃ₗ⁅K⁆ J :=
      { toFun := fun x ↦ ⟨e x.1, by
          have h : e x.1 ∈ φ (φ.symm J) := LieIdeal.mem_map x.2
          rwa [hEq] at h⟩
        invFun := fun y ↦ ⟨e.symm y.1, LieIdeal.mem_map y.2⟩
        map_add' := fun x y ↦ Subtype.ext (e.map_add x.1 y.1)
        map_smul' := fun t x ↦ Subtype.ext (e.map_smul t x.1)
        map_lie' := fun {x y} ↦ Subtype.ext (e.map_lie x.1 y.1)
        left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }
    exact (lie_abelian_iff_equiv_lie_abelian ψ₀).mpr hAb

/-- Over a field of characteristic zero, every Lie derivation of a finite-dimensional Lie algebra
`L` preserves `TauCeti.LieAlgebra.nilradical K L`. -/
theorem derivation_mem_nilradical_of_mem {K L : Type*} [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    (D : LieDerivation K L L) {n : L} (hn : n ∈ TauCeti.LieAlgebra.nilradical K L) :
    D n ∈ TauCeti.LieAlgebra.nilradical K L := by
  let ψ := D.lineHom
  let L₁ := L ⋊⁅ψ⁆ K
  let I : LieIdeal K L₁ := (LieAlgebra.SemiDirectSum.projr ψ).ker
  have hinl_mem : ∀ x : L, LieAlgebra.SemiDirectSum.inl ψ x ∈ I := fun x ↦ by
    rw [LieHom.mem_ker]
    rfl
  let eI : L ≃ₗ⁅K⁆ I :=
    { toFun := fun x ↦ ⟨LieAlgebra.SemiDirectSum.inl ψ x, hinl_mem x⟩
      invFun := fun z ↦ z.1.left
      map_add' := fun x y ↦ Subtype.ext (map_add (LieAlgebra.SemiDirectSum.inl ψ) x y)
      map_smul' := fun t x ↦ Subtype.ext (map_smul (LieAlgebra.SemiDirectSum.inl ψ) t x)
      map_lie' := fun {x y} ↦ Subtype.ext (LieHom.map_lie (LieAlgebra.SemiDirectSum.inl ψ) x y)
      left_inv := fun x ↦ rfl
      right_inv := fun ⟨⟨l, r⟩, h⟩ ↦ by
        have hr : r = 0 := h
        subst hr
        rfl }
  obtain ⟨S₁, hS₁⟩ := TauCeti.exists_leviComplement K L₁
  have hS₁ss : LieAlgebra.IsSemisimple K S₁ :=
    isSemisimple_of_lieEquiv ((LieAlgebra.radical K L₁).quotientEquivOfIsCompl S₁ hS₁)
  have hS₁kill : LieAlgebra.IsKilling K S₁ := inferInstance
  have hS₁triv : LieAlgebra.HasTrivialRadical K S₁ := inferInstance
  have hS₁cent : LieAlgebra.HasCentralRadical K S₁ :=
    LieAlgebra.hasCentralRadical_of_radical_le K S₁ (by rw [hS₁triv.radical_eq_bot]; exact bot_le)
  have hS₁leI : S₁.toSubmodule ≤ I.toSubmodule := by
    have hsup : LieAlgebra.center K S₁ ⊔ derivedSeries K S₁ 1 = ⊤ :=
      TauCeti.sup_center_derivedSeries_eq_top K S₁
    have hcent : LieAlgebra.center K S₁ = ⊥ := LieAlgebra.center_eq_bot K S₁
    rw [hcent, bot_sup_eq] at hsup
    intro s hs
    have hsD : (⟨s, hs⟩ : S₁) ∈ derivedSeries K S₁ 1 := hsup ▸ LieSubmodule.mem_top _
    exact derivedSeries_one_lineHom_le D
      (LieIdeal.derivedSeries_map_le 1 (LieIdeal.mem_map (f := S₁.incl) hsD))
  have hIR_sup : (I ⊓ LieAlgebra.radical K L₁).toSubmodule ⊔ S₁.toSubmodule = I.toSubmodule := by
    apply le_antisymm
    · exact sup_le inf_le_left hS₁leI
    · intro x hxI
      have htop : (LieAlgebra.radical K L₁).toSubmodule ⊔ S₁.toSubmodule = ⊤ :=
        hS₁.codisjoint.eq_top
      have hx : x ∈ (LieAlgebra.radical K L₁).toSubmodule ⊔ S₁.toSubmodule :=
        htop ▸ Submodule.mem_top
      obtain ⟨r, hr, s, hs, rfl⟩ := Submodule.mem_sup.mp hx
      have hrI : r ∈ I := by
        have hsub : r + s - s = r := add_sub_cancel_right r s
        rw [← hsub]
        exact I.sub_mem hxI (hS₁leI hs)
      exact Submodule.mem_sup.mpr ⟨r, ⟨hrI, hr⟩, s, hs, rfl⟩
  let R_I : LieIdeal K I := I.restrict (LieAlgebra.radical K L₁)
  let S_I : LieSubalgebra K I := S₁.comap I.incl
  have hIR_compl : IsCompl R_I.toSubmodule S_I.toSubmodule := by
    refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
    · rw [eq_bot_iff]
      rintro ⟨x, hxI⟩ ⟨hxR, hxS⟩
      have hdisj : Disjoint (LieAlgebra.radical K L₁).toSubmodule S₁.toSubmodule := hS₁.disjoint
      have hx0 : x = 0 := by
        rw [← Submodule.mem_bot (R := K)]
        exact hdisj.le_bot ⟨(LieIdeal.mem_restrict (I := I)).mp hxR, hxS⟩
      subst hx0
      rfl
    · rw [eq_top_iff]
      rintro ⟨x, hxI⟩ _
      have hx : x ∈ (I ⊓ LieAlgebra.radical K L₁).toSubmodule ⊔ S₁.toSubmodule := hIR_sup ▸ hxI
      obtain ⟨r, hr, s, hs, hrs⟩ := Submodule.mem_sup.mp hx
      refine Submodule.mem_sup.mpr
        ⟨⟨r, hr.1⟩, (LieIdeal.mem_restrict (I := I)).mpr hr.2, ⟨s, hS₁leI hs⟩, hs, Subtype.ext hrs⟩
  have hIR_sol : LieAlgebra.IsSolvable R_I :=
    LieIdeal.isSolvable_restrict I (LieAlgebra.radical K L₁)
  have heSI : S_I ≃ₗ⁅K⁆ S₁ :=
    { toFun := fun s ↦ ⟨s.1.1, s.2⟩
      invFun := fun s ↦ ⟨⟨s.1, hS₁leI s.2⟩, s.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      map_lie' := fun {_ _} ↦ rfl
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl }
  have hSI_kill : LieAlgebra.IsKilling K S_I := LieAlgebra.isKilling_of_equiv heSI.symm
  have hquot_kill : LieAlgebra.IsKilling K (I ⧸ R_I) :=
    LieAlgebra.isKilling_of_equiv (R_I.quotientEquivOfIsCompl S_I hIR_compl).symm
  have hradI : R_I = LieAlgebra.radical K I :=
    (LieAlgebra.hasTrivialRadical_quotient_iff R_I).mp inferInstance
  have hnI : eI n ∈ TauCeti.LieAlgebra.nilradical K I :=
    TauCeti.LieAlgebra.nilradical_map_equiv K L eI ▸ LieIdeal.mem_map hn
  have hnR₁ : LieAlgebra.SemiDirectSum.inl ψ n ∈ LieAlgebra.radical K L₁ := by
    have hnRadI : eI n ∈ LieAlgebra.radical K I := TauCeti.LieAlgebra.nilradical_le_radical K I hnI
    rw [← hradI] at hnRadI
    exact (LieIdeal.mem_restrict (I := I)).mp hnRadI
  have hbrN₁ : LieAlgebra.SemiDirectSum.inl ψ (D n) ∈ TauCeti.LieAlgebra.nilradical K L₁ := by
    rw [← LieDerivation.lie_inr_lineHom_one_inl D n]
    exact lie_radical_le_nilradical K L₁
      (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) hnR₁)
  have hDnI : eI (D n) ∈ TauCeti.LieAlgebra.nilradical K I := by
    let N₁ := TauCeti.LieAlgebra.nilradical K L₁
    let N_I : LieIdeal K I := N₁.comap I.incl
    have hnilJ : LieRing.IsNilpotent N_I :=
      (I.incl.lieIdealComap_injective N₁ I.incl_injective).lieAlgebra_isNilpotent
    exact LieIdeal.le_nilradical K I N_I hnilJ hbrN₁
  have hmap := TauCeti.LieAlgebra.nilradical_map_equiv K I eI.symm
  have hmem : eI.symm (eI (D n)) ∈ (TauCeti.LieAlgebra.nilradical K I).map eI.symm.toLieHom :=
    LieIdeal.mem_map hDnI
  rw [hmap, eI.symm_apply_apply] at hmem
  exact hmem

end DerivationInvariance

/-! ### 3. Direct products with semisimple Lie algebras -/

section ProdSemisimple

/-- Taking the direct product with a Noetherian Lie algebra `S` having trivial solvable radical
does not change the nilradical up to isomorphism. -/
def nilradicalProdEquiv (K L S : Type*) [CommRing K]
    [LieRing L] [LieAlgebra K L] [IsNoetherian K L]
    [LieRing S] [LieAlgebra K S] [IsNoetherian K S]
    [LieAlgebra.HasTrivialRadical K S] :
    TauCeti.LieAlgebra.nilradical K (L × S) ≃ₗ⁅K⁆ TauCeti.LieAlgebra.nilradical K L := by
  have hsnd : ∀ p ∈ TauCeti.LieAlgebra.nilradical K (L × S), p.2 = 0 := by
    have : LieAlgebra.IsSolvable
        ((TauCeti.LieAlgebra.nilradical K (L × S)).map (LieHom.snd K L S)) :=
      LieIdeal.isSolvable_map _ _ Prod.snd_surjective
    have hmap : (TauCeti.LieAlgebra.nilradical K (L × S)).map (LieHom.snd K L S) = ⊥ :=
      LieAlgebra.HasTrivialRadical.eq_bot_of_isSolvable
        ((TauCeti.LieAlgebra.nilradical K (L × S)).map (LieHom.snd K L S))
    intro p hp
    have hmem : p.2 ∈ (⊥ : LieIdeal K S) := hmap ▸ LieIdeal.mem_map hp
    exact (LieSubmodule.mem_bot p.2).mp hmem
  have hinl_mem : ∀ x ∈ TauCeti.LieAlgebra.nilradical K L,
      (x, (0 : S)) ∈ TauCeti.LieAlgebra.nilradical K (L × S) := by
    let inlHom : L →ₗ⁅K⁆ L × S := LieHom.inl K L S
    let J : LieIdeal K (L × S) :=
      { toSubmodule := (TauCeti.LieAlgebra.nilradical K L).toSubmodule.map inlHom.toLinearMap
        lie_mem := by
          rintro ⟨y, s⟩ _ ⟨x, hx, rfl⟩
          refine ⟨⁅y, x⁆, (TauCeti.LieAlgebra.nilradical K L).lie_mem hx, Prod.ext rfl ?_⟩
          simp [inlHom] }
    let eJ : TauCeti.LieAlgebra.nilradical K L ≃ₗ⁅K⁆ J :=
      { toFun := fun x ↦ ⟨(x.1, 0), ⟨x.1, x.2, rfl⟩⟩
        invFun := fun z ↦ ⟨z.1.1, by
          obtain ⟨x, hx, hxz⟩ := z.2
          have h1 : x = z.1.1 := (Prod.ext_iff.mp hxz).1
          exact h1 ▸ hx⟩
        map_add' := fun x₁ x₂ ↦ Subtype.ext (Prod.ext rfl (add_zero 0).symm)
        map_smul' := fun t x ↦ Subtype.ext (Prod.ext rfl (smul_zero t).symm)
        map_lie' := fun {x₁ x₂} ↦ Subtype.ext (Prod.ext rfl (lie_zero (0 : S)).symm)
        left_inv := fun x ↦ Subtype.ext rfl
        right_inv := fun ⟨⟨x, s⟩, ⟨x₀, hx₀, hxz⟩⟩ ↦ by
          have h1 : x₀ = x := (Prod.ext_iff.mp hxz).1
          have h2 : (0 : S) = s := (Prod.ext_iff.mp hxz).2
          subst h1
          subst h2
          rfl }
    have hJnil : LieRing.IsNilpotent J := eJ.symm.injective.lieAlgebra_isNilpotent
    intro x hx
    exact LieIdeal.le_nilradical K (L × S) J hJnil ⟨x, hx, rfl⟩
  have hfst_mem : ∀ p ∈ TauCeti.LieAlgebra.nilradical K (L × S),
      p.1 ∈ TauCeti.LieAlgebra.nilradical K L := by
    have hle : (TauCeti.LieAlgebra.nilradical K (L × S)).map (LieHom.fst K L S) ≤
        TauCeti.LieAlgebra.nilradical K L :=
      LieIdeal.le_nilradical K L _
        (LieIdeal.isNilpotent_map_of_surjective _ (LieHom.fst K L S) Prod.fst_surjective
          inferInstance)
    intro p hp
    exact hle (LieIdeal.mem_map hp)
  exact
    { toFun := fun p ↦ ⟨p.1.1, hfst_mem p.1 p.2⟩
      invFun := fun x ↦ ⟨(x.1, 0), hinl_mem x.1 x.2⟩
      map_add' := fun _ _ ↦ Subtype.ext rfl
      map_smul' := fun _ _ ↦ Subtype.ext rfl
      map_lie' := fun {_ _} ↦ Subtype.ext rfl
      left_inv := fun ⟨⟨x, s⟩, hp⟩ ↦ Subtype.ext (Prod.ext rfl (hsnd (x, s) hp).symm)
      right_inv := fun _ ↦ Subtype.ext rfl }

/-- Taking the direct product with a finite-dimensional Lie algebra `S` having trivial radical
preserves nilradical extensions over a field. -/
theorem isNilradicalExtension_prod_of_hasTrivialRadical {K N L S : Type*} [Field K]
    [LieRing N] [LieAlgebra K N] [LieRing L] [LieAlgebra K L]
    [LieRing S] [LieAlgebra K S] [FiniteDimensional K S] [LieAlgebra.HasTrivialRadical K S]
    (hL : IsNilradicalExtension K N L) :
    IsNilradicalExtension K N (L × S) := by
  rw [isNilradicalExtension_iff] at hL ⊢
  obtain ⟨hfinL, ⟨φ⟩⟩ := hL
  let _ : FiniteDimensional K L := hfinL
  exact ⟨inferInstance, ⟨(nilradicalProdEquiv K L S).trans φ⟩⟩

/-- For any finite-dimensional nilpotent Lie algebra `N` and finite-dimensional semisimple Lie
algebra `S` over a field, the direct product `N × S` is a nilradical extension of `N`. -/
theorem isNilradicalExtension_prod_isSemisimple {K N S : Type*} [Field K]
    [LieRing N] [LieAlgebra K N] [FiniteDimensional K N] [LieRing.IsNilpotent N]
    [LieRing S] [LieAlgebra K S] [FiniteDimensional K S] [LieAlgebra.IsSemisimple K S] :
    IsNilradicalExtension K N (N × S) :=
  isNilradicalExtension_prod_of_hasTrivialRadical (isNilradicalExtension_self K N)

end ProdSemisimple

/-! ### 4. Nilpotent generation by complements of `[N, N]` and characteristic nilpotency -/

section CharacteristicallyNilpotent

/-- In a finite-dimensional nilpotent Lie algebra `N`, any submodule `V` such that
`V ⊔ [N, N] = ⊤` generates `N` as a Lie subalgebra. -/
theorem lieSpan_eq_top_of_sup_derivedSeries_eq_top {K N : Type*} [CommRing K]
    [LieRing N] [LieAlgebra K N] [LieRing.IsNilpotent N]
    {V : Submodule K N} (hV : V ⊔ (derivedSeries K N 1).toSubmodule = ⊤) :
    LieSubalgebra.lieSpan K N (V : Set N) = ⊤ := by
  let S := LieSubalgebra.lieSpan K N (V : Set N)
  have hVleS : V ≤ S.toSubmodule := LieSubalgebra.subset_lieSpan
  have hlcs : ∀ j : ℕ, ⊤ ≤ S.toSubmodule ⊔ (lowerCentralSeries K N N j).toSubmodule := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hC1 : (lowerCentralSeries K N N 1).toSubmodule ≤
          S.toSubmodule ⊔ (lowerCentralSeries K N N (j + 1)).toSubmodule := by
        rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero,
          LieSubmodule.lieIdeal_oper_eq_linear_span']
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨x, -, y, -, rfl⟩
        obtain ⟨s₁, hs₁, c₁, hc₁, rfl⟩ := Submodule.mem_sup.mp (ih (Submodule.mem_top : x ∈ ⊤))
        obtain ⟨s₂, hs₂, c₂, hc₂, rfl⟩ := Submodule.mem_sup.mp (ih (Submodule.mem_top : y ∈ ⊤))
        have hbr : ⁅s₁ + c₁, s₂ + c₂⁆ =
            ⁅s₁, s₂⁆ + (⁅s₁, c₂⁆ - ⁅s₂, c₁⁆ + ⁅c₁, c₂⁆) := by
          rw [add_lie, lie_add, lie_add, ← lie_skew c₁ s₂]
          abel
        rw [hbr]
        refine Submodule.add_mem _ (Submodule.mem_sup_left (S.lie_mem hs₁ hs₂))
          (Submodule.mem_sup_right ?_)
        rw [LieModule.lowerCentralSeries_succ]
        have h1 : ⁅s₁, c₂⁆ ∈ ⁅(⊤ : LieIdeal K N), lowerCentralSeries K N N j⁆ :=
          LieSubmodule.lie_mem_lie (LieSubmodule.mem_top s₁) hc₂
        have h2 : ⁅s₂, c₁⁆ ∈ ⁅(⊤ : LieIdeal K N), lowerCentralSeries K N N j⁆ :=
          LieSubmodule.lie_mem_lie (LieSubmodule.mem_top s₂) hc₁
        have h3 : ⁅c₁, c₂⁆ ∈ ⁅(⊤ : LieIdeal K N), lowerCentralSeries K N N j⁆ :=
          LieSubmodule.lie_mem_lie (LieSubmodule.mem_top c₁) hc₂
        exact add_mem (sub_mem h1 h2) h3
      intro x _
      have hx : x ∈ V ⊔ (derivedSeries K N 1).toSubmodule :=
        hV ▸ (Submodule.mem_top : x ∈ (⊤ : Submodule K N))
      obtain ⟨v, hv, d, hd, rfl⟩ := Submodule.mem_sup.mp hx
      have hd' : d ∈ (lowerCentralSeries K N N 1).toSubmodule := hd
      exact Submodule.add_mem _ (Submodule.mem_sup_left (hVleS hv)) (hC1 hd')
  obtain ⟨k, hk⟩ := LieModule.IsNilpotent.nilpotent K N N
  have htop : ⊤ ≤ S.toSubmodule := by
    have h := hlcs k
    rw [hk, LieSubmodule.bot_toSubmodule, sup_bot_eq] at h
    exact h
  exact LieSubalgebra.toSubmodule_injective (le_antisymm le_top htop)

/-- If every derivation of a finite-dimensional Lie algebra `N` over a characteristic-zero field
is a nilpotent endomorphism, then every solvable extension of `N` is isomorphic to `N`. -/
theorem equiv_of_isSolvableExtension_of_forall_isNilpotent_derivation {K N L : Type*}
    [Field K] [CharZero K] [LieRing N] [LieAlgebra K N] [LieRing L] [LieAlgebra K L]
    (hExt : IsSolvableExtension K N L)
    (hNilDer : ∀ D : LieDerivation K N N, IsNilpotent (D : Module.End K N)) :
    Nonempty (L ≃ₗ⁅K⁆ N) := by
  obtain ⟨⟨hfinL, ⟨φ⟩⟩, hsolL⟩ := hExt
  let _ : FiniteDimensional K L := hfinL
  let N_L := TauCeti.LieAlgebra.nilradical K L
  have hNilL : LieRing.IsNilpotent L := by
    rw [LieAlgebra.isNilpotent_iff_forall (R := K)]
    intro x
    let D₀ : LieDerivation K N_L N_L := LieIdeal.ad N_L x
    let D : LieDerivation K N N := lieDerivationCongr φ D₀
    obtain ⟨k, hk⟩ := hNilDer D
    refine ⟨k + 1, ?_⟩
    ext y
    have hbr : ⁅x, y⁆ ∈ N_L :=
      TauCeti.derivedSeries_le_nilradical_of_isSolvable
        (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (LieSubmodule.mem_top y))
    have hiter : ∀ (j : ℕ) (z : N_L),
        (((LieAlgebra.ad K L x : Module.End K L) ^ j) (z : L)) =
          (((D₀ : Module.End K N_L) ^ j) z : N_L) := by
      intro j
      induction j with
      | zero => intro z; rfl
      | succ j ih =>
        intro z
        rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', mul_apply_eq_comp, LieAlgebra.ad_apply]
        change ⁅x, (((D₀ : Module.End K N_L) ^ j) z : L)⁆ =
          (D₀ (((D₀ : Module.End K N_L) ^ j) z) : L)
        rw [LieIdeal.ad_apply_apply]
        rfl
    have hconj : ∀ (j : ℕ) (z : N_L),
        ((D : Module.End K N) ^ j) (φ z) = φ (((D₀ : Module.End K N_L) ^ j) z) := by
      intro j
      induction j with
      | zero => intro z; rfl
      | succ j ih =>
        intro z
        rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', mul_apply_eq_comp]
        change φ (D₀ (φ.symm (φ (((D₀ : Module.End K N_L) ^ j) z)))) =
          φ (D₀ (((D₀ : Module.End K N_L) ^ j) z))
        rw [φ.symm_apply_apply]
    rw [pow_succ, mul_apply_eq_comp, LieAlgebra.ad_apply, hiter k ⟨⁅x, y⁆, hbr⟩]
    have h0 : ((D : Module.End K N) ^ k) (φ ⟨⁅x, y⁆, hbr⟩) = 0 := by
      rw [hk]
      rfl
    rw [hconj k ⟨⁅x, y⁆, hbr⟩] at h0
    have h0' : ((D₀ : Module.End K N_L) ^ k) ⟨⁅x, y⁆, hbr⟩ = 0 :=
      φ.injective (by
        change φ (((D₀ : Module.End K N_L) ^ k) ⟨⁅x, y⁆, hbr⟩) = φ 0
        rw [h0, map_zero])
    simp [h0']
  have htop : N_L = ⊤ := TauCeti.LieAlgebra.nilradical_eq_top_of_isNilpotent K L
  let eTop : N_L ≃ₗ⁅K⁆ L :=
    { toFun := fun x ↦ x.1
      invFun := fun x ↦ ⟨x, htop ▸ LieSubmodule.mem_top x⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      map_lie' := fun {_ _} ↦ rfl
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ rfl }
  exact ⟨eTop.symm.trans φ⟩

private noncomputable def baseChangeDerivLift {K A N : Type*} [Field K] [Field A] [Algebra K A]
    [LieRing N] [LieAlgebra K N] :
    (A ⊗[K] LieDerivation K N N) →ₗ⁅A⁆ LieDerivation A (A ⊗[K] N) (A ⊗[K] N) :=
  let bilin : A →ₗ[A] LieDerivation K N N →ₗ[K] LieDerivation A (A ⊗[K] N) (A ⊗[K] N) :=
    { toFun := fun a ↦
        { toFun := fun D ↦ a • D.baseChange A
          map_add' := fun D₁ D₂ ↦ by rw [LieDerivation.baseChange_add, smul_add]
          map_smul' := fun t D ↦ by
            ext z
            rw [LieDerivation.baseChange_smul]
            change a • (algebraMap K A t • D.baseChange A z) = t • (a • D.baseChange A z)
            rw [algebraMap_smul, smul_comm] }
      map_add' := fun a₁ a₂ ↦ by ext D z; simp [add_smul]
      map_smul' := fun c a ↦ by ext D z; simp [smul_smul] }
  let lin : (A ⊗[K] LieDerivation K N N) →ₗ[A] LieDerivation A (A ⊗[K] N) (A ⊗[K] N) :=
    TensorProduct.AlgebraTensorModule.lift bilin
  { __ := lin
    map_lie' := by
      intro x y
      induction x using TensorProduct.inductionOn with
      | tmul a D₁ =>
        induction y using TensorProduct.inductionOn with
        | tmul b D₂ =>
          have h1 : lin ((a * b) ⊗ₜ ⁅D₁, D₂⁆) = (a * b) • (⁅D₁, D₂⁆).baseChange A := rfl
          have h2 : lin (a ⊗ₜ D₁) = a • D₁.baseChange A := rfl
          have h3 : lin (b ⊗ₜ D₂) = b • D₂.baseChange A := rfl
          change lin ((a * b) ⊗ₜ ⁅D₁, D₂⁆) = ⁅lin (a ⊗ₜ D₁), lin (b ⊗ₜ D₂)⁆
          rw [h1, h2, h3, LieDerivation.baseChange_lie, smul_lie, lie_smul, smul_smul]
        | add y₁ y₂ hy₁ hy₂ =>
          change lin ⁅a ⊗ₜ D₁, y₁ + y₂⁆ = ⁅lin (a ⊗ₜ D₁), lin (y₁ + y₂)⁆
          rw [lie_add, lin.map_add, lin.map_add, lie_add]
          exact congrArg₂ (· + ·) hy₁ hy₂
      | add x₁ x₂ hx₁ hx₂ =>
        change lin ⁅x₁ + x₂, y⁆ = ⁅lin (x₁ + x₂), lin y⁆
        rw [add_lie, lin.map_add, lin.map_add, add_lie]
        exact congrArg₂ (· + ·) hx₁ hx₂ }

private theorem sum_lie_finset {ι M : Type*} [LieRing M]
    (s : Finset ι) (f : ι → M) (y : M) :
    ⁅∑ i ∈ s, f i, y⁆ = ∑ i ∈ s, ⁅f i, y⁆ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, add_lie, ih, Finset.sum_insert ha]

private theorem lie_sum_finset {ι M : Type*} [LieRing M]
    (x : M) (s : Finset ι) (f : ι → M) :
    ⁅x, ∑ i ∈ s, f i⁆ = ∑ i ∈ s, ⁅x, f i⁆ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, lie_add, ih, Finset.sum_insert ha]

private theorem finsupp_sum_finset_apply {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → α →₀ M) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Finsupp.add_apply, ih, Finset.sum_insert hx]

private theorem lieDerivation_sum_apply {K L M : Type*} [CommRing K]
    [LieRing L] [LieAlgebra K L] [AddCommGroup M] [Module K M] [LieRingModule L M]
    [LieModule K L M] {ι : Type*} (s : Finset ι) (f : ι → LieDerivation K L M) (x : L) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, LieDerivation.coe_add, Pi.add_apply, ih, Finset.sum_insert ha]

private theorem surjective_baseChangeDerivLift {K A N : Type*} [Field K] [Field A] [Algebra K A]
    [LieRing N] [LieAlgebra K N] [FiniteDimensional K N] :
    Function.Surjective (baseChangeDerivLift (K := K) (A := A) (N := N)) := by
  classical
  intro D
  let bN := Module.finBasis K N
  let bA := bN.baseChange A
  let coords : Fin (Module.finrank K N) × Fin (Module.finrank K N) → A :=
    fun p ↦ bA.repr (D (1 ⊗ₜ[K] bN p.2)) p.1
  let F : Submodule K A := Submodule.span K (Set.range coords)
  have hFfin : FiniteDimensional K F :=
    FiniteDimensional.span_of_finite K (Set.finite_range coords)
  let bF := Module.finBasis K F
  have hcoord_mem : ∀ i j, coords (i, j) ∈ F := fun i j ↦
    Submodule.subset_span ⟨(i, j), rfl⟩
  let α : Fin (Module.finrank K F) → Fin (Module.finrank K N) → Fin (Module.finrank K N) → K :=
    fun k i j ↦ bF.repr ⟨coords (i, j), hcoord_mem i j⟩ k
  have hcoord_eq : ∀ i j,
      coords (i, j) = ∑ k, α k i j • (bF k : A) := fun i j ↦ by
    have hsum : ∑ k, α k i j • bF k = ⟨coords (i, j), hcoord_mem i j⟩ :=
      bF.sum_repr ⟨coords (i, j), hcoord_mem i j⟩
    have hval := congrArg Subtype.val hsum
    simpa [Submodule.coe_sum, Submodule.coe_smul] using hval.symm
  let Dlin : Fin (Module.finrank K F) → (N →ₗ[K] N) := fun k ↦
    bN.constr K fun j ↦ ∑ i, α k i j • bN i
  have hD_apply_basis : ∀ j,
      D (1 ⊗ₜ[K] bN j) = ∑ k, (bF k : A) ⊗ₜ[K] Dlin k (bN j) := fun j ↦ by
    have hrepr : D (1 ⊗ₜ[K] bN j) = ∑ i, coords (i, j) • bA i :=
      (bA.sum_repr (D (1 ⊗ₜ[K] bN j))).symm
    rw [hrepr]
    simp_rw [hcoord_eq, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hDlin : Dlin k (bN j) = ∑ i, α k i j • bN i := bN.constr_basis K _ j
    rw [hDlin, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Basis.baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
      ← TensorProduct.smul_tmul]
  have hD_apply : ∀ z : N, D (1 ⊗ₜ[K] z) = ∑ k, (bF k : A) ⊗ₜ[K] Dlin k z := by
    let g₁ : N →ₗ[K] A ⊗[K] N :=
      { toFun := fun z ↦ D ((1 : A) ⊗ₜ[K] z)
        map_add' := fun z₁ z₂ ↦ by rw [TensorProduct.tmul_add, map_add]
        map_smul' := fun t z ↦ by
          rw [TensorProduct.tmul_smul, ← algebraMap_smul A t, map_smul,
            RingHom.id_apply, algebraMap_smul] }
    let g₂ : N →ₗ[K] A ⊗[K] N :=
      { toFun := fun z ↦ ∑ k, (bF k : A) ⊗ₜ[K] Dlin k z
        map_add' := fun z₁ z₂ ↦ by
          simp_rw [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib]
        map_smul' := fun t z ↦ by
          simp_rw [map_smul, TensorProduct.tmul_smul, Finset.smul_sum]
          rfl }
    have hEq : g₁ = g₂ := bN.ext hD_apply_basis
    exact DFunLike.congr_fun hEq
  have hleib_basis : ∀ j₁ j₂ k,
      Dlin k ⁅bN j₁, bN j₂⁆ = ⁅Dlin k (bN j₁), bN j₂⁆ + ⁅bN j₁, Dlin k (bN j₂)⁆ := by
    intro j₁ j₂
    let err : Fin (Module.finrank K F) → N := fun m ↦
      Dlin m ⁅bN j₁, bN j₂⁆ - ⁅Dlin m (bN j₁), bN j₂⁆ - ⁅bN j₁, Dlin m (bN j₂)⁆
    have hsumA : ∑ m, (bF m : A) ⊗ₜ[K] err m = 0 := by
      have hbr : ⁅(1 : A) ⊗ₜ[K] bN j₁, (1 : A) ⊗ₜ[K] bN j₂⁆ =
          (1 : A) ⊗ₜ[K] ⁅bN j₁, bN j₂⁆ := by
        rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul]
      have h1 : D ⁅(1 : A) ⊗ₜ[K] bN j₁, (1 : A) ⊗ₜ[K] bN j₂⁆ =
          ∑ m, (bF m : A) ⊗ₜ[K] Dlin m ⁅bN j₁, bN j₂⁆ := by
        rw [hbr]
        exact hD_apply ⁅bN j₁, bN j₂⁆
      have h2 : ⁅D ((1 : A) ⊗ₜ[K] bN j₁), (1 : A) ⊗ₜ[K] bN j₂⁆ =
          ∑ m, (bF m : A) ⊗ₜ[K] ⁅Dlin m (bN j₁), bN j₂⁆ := by
        rw [hD_apply (bN j₁), sum_lie_finset]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [LieAlgebra.ExtendScalars.bracket_tmul, mul_one]
      have h3 : ⁅(1 : A) ⊗ₜ[K] bN j₁, D ((1 : A) ⊗ₜ[K] bN j₂)⁆ =
          ∑ m, (bF m : A) ⊗ₜ[K] ⁅bN j₁, Dlin m (bN j₂)⁆ := by
        rw [hD_apply (bN j₂), lie_sum_finset]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul]
      have hleibD : D ⁅(1 : A) ⊗ₜ[K] bN j₁, (1 : A) ⊗ₜ[K] bN j₂⁆ -
          ⁅D ((1 : A) ⊗ₜ[K] bN j₁), (1 : A) ⊗ₜ[K] bN j₂⁆ -
          ⁅(1 : A) ⊗ₜ[K] bN j₁, D ((1 : A) ⊗ₜ[K] bN j₂)⁆ = 0 := by
        rw [D.apply_lie_eq_add]
        abel
      rw [h1, h2, h3] at hleibD
      simp_rw [← Finset.sum_sub_distrib, ← TensorProduct.tmul_sub] at hleibD
      exact hleibD
    have hinj : Function.Injective (F.subtype.rTensor N) :=
      Module.Flat.rTensor_preserves_injective_linearMap F.subtype F.injective_subtype
    have hsumF : ∑ m, bF m ⊗ₜ[K] err m = 0 := by
      apply hinj
      rw [map_zero, map_sum]
      refine Eq.trans (Finset.sum_congr rfl fun m _ ↦ ?_) hsumA
      exact LinearMap.rTensor_tmul N F.subtype (err m) (bF m)
    let bFN := bF.tensorProduct bN
    have hexp : ∑ m, ∑ i, (bN.repr (err m) i) • bFN (m, i) = 0 := by
      rw [← hsumF]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      conv_rhs => rw [← bN.sum_repr (err m)]
      rw [TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [TensorProduct.tmul_smul, Basis.tensorProduct_apply]
    have hcoord0 : ∀ m i, bN.repr (err m) i = 0 := by
      intro m i
      have hzero := congrArg bFN.repr hexp
      rw [map_zero, map_sum] at hzero
      have hmi := DFunLike.congr_fun hzero (m, i)
      rw [finsupp_sum_finset_apply] at hmi
      simp_rw [map_sum, finsupp_sum_finset_apply, map_smul, Finsupp.smul_apply,
        bFN.repr_self, Finsupp.single_apply] at hmi
      rw [Finset.sum_eq_single m (fun a _ ha ↦
        Finset.sum_eq_zero fun b _ ↦ by
          have hne : (a, b) ≠ (m, i) := fun h ↦ ha (congrArg Prod.fst h)
          simp [hne])
        (by simp)] at hmi
      rw [Finset.sum_eq_single i (fun b _ hb ↦ by
        have hne : (m, b) ≠ (m, i) := fun h ↦ hb (congrArg Prod.snd h)
        simp [hne])
        (by simp)] at hmi
      simpa using hmi
    intro m
    have herr0 : err m = 0 := bN.repr.injective (by
      ext i
      rw [map_zero, Finsupp.coe_zero, Pi.zero_apply]
      exact hcoord0 m i)
    dsimp only [err] at herr0
    rw [sub_sub] at herr0
    exact sub_eq_zero.mp herr0
  have hleib : ∀ k x y, Dlin k ⁅x, y⁆ = ⁅Dlin k x, y⁆ + ⁅x, Dlin k y⁆ := by
    intro k x y
    rw [← bN.sum_repr x, ← bN.sum_repr y]
    have hL : Dlin k ⁅∑ j₁, (bN.repr x j₁) • bN j₁, ∑ j₂, (bN.repr y j₂) • bN j₂⁆ =
        ∑ j₁, ∑ j₂, ((bN.repr x j₁) * (bN.repr y j₂)) •
          (⁅Dlin k (bN j₁), bN j₂⁆ + ⁅bN j₁, Dlin k (bN j₂)⁆) := by
      rw [sum_lie_finset, map_sum]
      refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      rw [lie_sum_finset, map_sum]
      refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
      rw [smul_lie, lie_smul, map_smul, map_smul, hleib_basis j₁ j₂ k, smul_smul]
    have hR1 : ⁅Dlin k (∑ j₁, (bN.repr x j₁) • bN j₁), ∑ j₂, (bN.repr y j₂) • bN j₂⁆ =
        ∑ j₁, ∑ j₂, ((bN.repr x j₁) * (bN.repr y j₂)) • ⁅Dlin k (bN j₁), bN j₂⁆ := by
      rw [map_sum, sum_lie_finset]
      refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      rw [lie_sum_finset]
      refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
      rw [map_smul, smul_lie, lie_smul, smul_smul]
    have hR2 : ⁅∑ j₁, (bN.repr x j₁) • bN j₁, Dlin k (∑ j₂, (bN.repr y j₂) • bN j₂)⁆ =
        ∑ j₁, ∑ j₂, ((bN.repr x j₁) * (bN.repr y j₂)) • ⁅bN j₁, Dlin k (bN j₂)⁆ := by
      rw [sum_lie_finset]
      refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      rw [map_sum, lie_sum_finset]
      refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
      rw [map_smul, smul_lie, lie_smul, smul_smul]
    rw [hL, hR1, hR2]
    simp_rw [smul_add, Finset.sum_add_distrib]
  let Dder : Fin (Module.finrank K F) → LieDerivation K N N := fun k ↦
    { toLinearMap := Dlin k
      leibniz' := fun a b ↦ by rw [hleib k a b, ← lie_skew b, sub_neg_eq_add, add_comm] }
  refine ⟨∑ k, (bF k : A) ⊗ₜ[K] Dder k, ?_⟩
  rw [map_sum]
  ext z
  induction z using TensorProduct.inductionOn with
  | tmul a y =>
    have ha : a ⊗ₜ[K] y = a • ((1 : A) ⊗ₜ[K] y) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [ha, map_smul, map_smul, hD_apply y]
    congr 1
    change (∑ k, (bF k : A) • (Dder k).baseChange A) ((1 : A) ⊗ₜ[K] y) =
      ∑ k, (bF k : A) ⊗ₜ[K] Dlin k y
    rw [lieDerivation_sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [LieDerivation.coe_smul, Pi.smul_apply, LieDerivation.baseChange_tmul,
      TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rfl
  | add z₁ z₂ hz₁ hz₂ =>
    simp only [map_add] at hz₁ hz₂ ⊢
    rw [hz₁, hz₂]

private theorem isNilpotent_end_of_charNilpotent_algClosed {K N : Type*}
    [Field K] [CharZero K] [IsAlgClosed K] [LieRing N] [LieAlgebra K N]
    [FiniteDimensional K N] [LieRing.IsNilpotent N]
    (hChar : LieRing.IsNilpotent (LieDerivation K N N))
    (hdim : Module.finrank K N ≠ 1) (D : LieDerivation K N N) :
    IsNilpotent (D : Module.End K N) := by
  classical
  obtain ⟨D_nil, D_ss, _, _, hnil, hss, rfl⟩ := LieDerivation.exists_isNilpotent_isSemisimple D
  suffices hzero : D_ss = 0 by
    rw [hzero, add_zero]
    exact hnil
  by_contra hne
  have hNnt : Nontrivial N := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    exact hne (DFunLike.ext D_ss 0 fun x ↦ Subsingleton.elim _ _)
  let f : Module.End K N := (D_ss : Module.End K N)
  let W : Submodule K N := (derivedSeries K N 1).toSubmodule
  have hWinv : W ∈ f.invtSubmodule := by
    rw [Module.End.mem_invtSubmodule]
    intro w hw
    rw [Submodule.mem_comap]
    change w ∈ ⁅(⊤ : LieIdeal K N), (⊤ : LieIdeal K N)⁆ at hw
    change D_ss w ∈ ⁅(⊤ : LieIdeal K N), (⊤ : LieIdeal K N)⁆
    rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hw
    refine Submodule.span_induction
      (p := fun y _ ↦ D_ss y ∈ ⁅(⊤ : LieIdeal K N), (⊤ : LieIdeal K N)⁆)
      (fun _ h ↦ ?_) (by rw [map_zero]; exact zero_mem _)
      (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
      (fun t _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ t ha) hw
    rcases h with ⟨a, -, b, -, rfl⟩
    rw [D_ss.apply_lie_eq_add]
    exact add_mem
      (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _))
      (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _))
  obtain ⟨V, hVinv, hWV⟩ := (Module.End.isSemisimple_iff.mp hss) W hWinv
  have hVnt : Nontrivial V := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have hVbot : V = ⊥ := Submodule.eq_bot_of_subsingleton
    have hWtop : W = ⊤ := by
      have hsup := hWV.codisjoint.eq_top
      rwa [hVbot, sup_bot_eq] at hsup
    have hspan : LieSubalgebra.lieSpan K N ((⊥ : Submodule K N) : Set N) = ⊤ :=
      lieSpan_eq_top_of_sup_derivedSeries_eq_top (by rw [bot_sup_eq]; exact hWtop)
    have hbot : (LieSubalgebra.lieSpan K N ((⊥ : Submodule K N) : Set N)) = ⊥ :=
      le_bot_iff.mp (LieSubalgebra.lieSpan_le.mpr (by simp))
    have hNbot : (⊤ : LieSubalgebra K N) = ⊥ := hspan.symm.trans hbot
    obtain ⟨x, hx⟩ := exists_ne (0 : N)
    have hx0 : x ∈ (⊥ : LieSubalgebra K N) := hNbot ▸ LieSubalgebra.mem_top x
    exact hx ((LieSubalgebra.mem_bot x).mp hx0)
  let Z : Submodule K N := (LieAlgebra.center K N).toSubmodule
  have hZinv : Z ∈ f.invtSubmodule := by
    rw [Module.End.mem_invtSubmodule]
    intro z hz
    rw [Submodule.mem_comap]
    change D_ss z ∈ LieAlgebra.center K N
    change z ∈ LieAlgebra.center K N at hz
    rw [LieModule.mem_maxTrivSubmodule] at hz ⊢
    intro y
    have h0 : D_ss ⁅z, y⁆ = 0 := by rw [← lie_skew z y, hz y, neg_zero, map_zero]
    rw [D_ss.apply_lie_eq_add, ← lie_skew z (D_ss y), hz (D_ss y), neg_zero, zero_add] at h0
    rw [← lie_skew y (D_ss z), h0, neg_zero]
  have hZnt : Nontrivial Z := LieModule.nontrivial_max_triv_of_isNilpotent K N N
  let fV : Module.End K V := f.restrict ((Module.End.mem_invtSubmodule f).mp hVinv)
  let fZ : Module.End K Z := f.restrict ((Module.End.mem_invtSubmodule f).mp hZinv)
  have hfVss : fV.IsSemisimple := hss.restrict _
  have hfZss : fZ.IsSemisimple := hss.restrict _
  have hEigKey : ∀ (v : V) (μ : K) (z : Z) (ν : K),
      v ≠ 0 → fV v = μ • v → z ≠ 0 → fZ z = ν • z → μ = ν := by
    intro v μ z ν hv0 hv_eig hz0 hz_eig
    let Eμ := fV.eigenspace μ
    have hEμinv : Eμ ∈ fV.invtSubmodule := Module.End.eigenspace_mem_invtSubmodule fV μ
    obtain ⟨Q, hQinv, hEQ⟩ := (Module.End.isSemisimple_iff.mp hfVss) Eμ hEμinv
    let πE : V →ₗ[K] Eμ := Eμ.projectionOnto Q hEQ
    have hπE_eig : ∀ x : V, πE (fV x) = μ • πE x := by
      intro x
      have hx : x ∈ Eμ ⊔ Q := hEQ.codisjoint.eq_top ▸ Submodule.mem_top
      obtain ⟨e, he, q, hq, rfl⟩ := Submodule.mem_sup.mp hx
      have hfe : fV e = μ • e := Module.End.mem_eigenspace_iff.mp he
      have hfq : fV q ∈ Q := ((Module.End.mem_invtSubmodule fV).mp hQinv) hq
      rw [map_add fV, map_add πE, map_add πE, smul_add, hfe, map_smul,
        Submodule.projectionOnto_apply_left hEQ ⟨e, he⟩,
        Submodule.projectionOnto_apply_right hEQ ⟨q, hq⟩,
        Submodule.projectionOnto_apply_right hEQ ⟨fV q, hfq⟩,
        smul_zero, add_zero]
    have hvE : v ∈ Eμ := Module.End.mem_eigenspace_iff.mpr hv_eig
    let bE := Module.finBasis K Eμ
    have hEx : ∃ i, bE.coord i ⟨v, hvE⟩ ≠ 0 := by
      by_contra! hall
      have hv0' : (⟨v, hvE⟩ : Eμ) = 0 := bE.ext_elem fun i ↦ by simpa using hall i
      exact hv0 (congrArg Subtype.val hv0')
    obtain ⟨iE, hα⟩ := hEx
    let α : Module.Dual K Eμ := bE.coord iE
    let gV : V →ₗ[K] K := (α (⟨v, hvE⟩ : Eμ))⁻¹ • (α.comp πE)
    have hgVv : gV v = 1 := by
      simp only [gV, LinearMap.smul_apply, LinearMap.comp_apply, πE,
        Submodule.projectionOnto_apply_left hEQ ⟨v, hvE⟩, smul_eq_mul]
      exact inv_mul_cancel₀ hα
    have hgV_eig : ∀ x : V, gV (fV x) = μ * gV x := by
      intro x
      simp only [gV, LinearMap.smul_apply, LinearMap.comp_apply, hπE_eig x, map_smul, smul_eq_mul]
      ring
    let πV : N →ₗ[K] V := V.projectionOnto W hWV.symm
    let g : N →ₗ[K] K := gV.comp πV
    have hgv : g (v : N) = 1 := by
      simp [g, πV, Submodule.projectionOnto_apply_left hWV.symm v, hgVv]
    have hgW : ∀ w ∈ W, g w = 0 := fun w hw ↦ by
      simp [g, πV, Submodule.projectionOnto_apply_right hWV.symm ⟨w, hw⟩]
    have hg_eig : ∀ x : N, g (D_ss x) = μ * g x := by
      intro x
      have hx : x ∈ V ⊔ W := hWV.symm.codisjoint.eq_top ▸ Submodule.mem_top
      obtain ⟨y, hy, w, hw, rfl⟩ := Submodule.mem_sup.mp hx
      have hDyV : D_ss y ∈ V := ((Module.End.mem_invtSubmodule f).mp hVinv) hy
      have hDwW : D_ss w ∈ W := ((Module.End.mem_invtSubmodule f).mp hWinv) hw
      rw [map_add D_ss y w, map_add g, map_add g, hgW w hw, hgW (D_ss w) hDwW, add_zero, add_zero]
      have hy_eq : g y = gV ⟨y, hy⟩ := by
        simp [g, πV, Submodule.projectionOnto_apply_left hWV.symm ⟨y, hy⟩]
      have hDy_eq : g (D_ss y) = gV ⟨D_ss y, hDyV⟩ := by
        simp [g, πV, Submodule.projectionOnto_apply_left hWV.symm ⟨D_ss y, hDyV⟩]
      rw [hy_eq, hDy_eq]
      exact hgV_eig ⟨y, hy⟩
    let φ : LieDerivation K N N :=
      { toLinearMap := g.smulRight (z : N)
        leibniz' := fun x y ↦ by
          have hbrW : ⁅x, y⁆ ∈ W :=
            LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (LieSubmodule.mem_top y)
          simp only [LinearMap.smulRight_apply, hgW ⁅x, y⁆ hbrW, zero_smul]
          have hzZ : (z : N) ∈ LieAlgebra.center K N := z.2
          simp only [lie_smul, (LieModule.mem_maxTrivSubmodule K N N (z : N)).1 hzZ,
            smul_zero, sub_self] }
    have hadφ1 : (LieAlgebra.ad K (LieDerivation K N N) D_ss :
        Module.End K (LieDerivation K N N)) φ = (ν - μ) • φ := by
      ext x
      rw [LieAlgebra.ad_apply, LieDerivation.commutator_apply]
      change D_ss (g x • (z : N)) - g (D_ss x) • (z : N) = (ν - μ) • (g x • (z : N))
      have hDz : D_ss (z : N) = ν • (z : N) := Subtype.ext_iff.mp hz_eig
      rw [map_smul D_ss (g x) (z : N), hDz, hg_eig x, smul_smul, smul_smul, ← sub_smul]
      congr 1
      ring
    have hadφ : ∀ k : ℕ,
        ((LieAlgebra.ad K (LieDerivation K N N) D_ss :
          Module.End K (LieDerivation K N N)) ^ k) φ = (ν - μ) ^ k • φ := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hadφ1, smul_smul, mul_comm, ← pow_succ']
    obtain ⟨k, hk⟩ := LieModule.isNilpotent_toEnd_of_isNilpotent K
      (LieDerivation K N N) (LieDerivation K N N) D_ss
    have h0 : (ν - μ) ^ k • φ = 0 := by
      have hk' : ((LieAlgebra.ad K (LieDerivation K N N) D_ss :
          Module.End K (LieDerivation K N N)) ^ k) = 0 := hk
      rw [← hadφ k, hk', LinearMap.zero_apply]
    have h0v := DFunLike.congr_fun h0 (v : N)
    simp only [LieDerivation.coe_smul, Pi.smul_apply, LieDerivation.coe_zero] at h0v
    change (ν - μ) ^ k • (g (v : N) • (z : N)) = 0 at h0v
    rw [hgv, one_smul, smul_eq_zero] at h0v
    have hpow : (ν - μ) ^ k = 0 := h0v.resolve_right (by simpa using hz0)
    have hsub0 : ν - μ = 0 := eq_zero_of_pow_eq_zero hpow
    exact (sub_eq_zero.mp hsub0).symm
  obtain ⟨c, hc⟩ := fZ.exists_eigenvalue
  obtain ⟨z₀, hz₀_eig, hz₀_ne⟩ := hc.exists_hasEigenvector
  have hz₀_eq : fZ z₀ = c • z₀ := Module.End.mem_genEigenspace_one.mp hz₀_eig
  have hV_scalar : ∀ v : V, D_ss (v : N) = c • (v : N) := by
    have hsup : ⨆ μ : K, fV.eigenspace μ = ⊤ := hfVss.iSup_eigenspace_eq_top
    intro v
    have hv : v ∈ ⨆ μ : K, fV.eigenspace μ := hsup ▸ Submodule.mem_top
    refine Submodule.iSup_induction (motive := fun v : V ↦ D_ss (v : N) = c • (v : N))
      _ hv (fun μ x hx ↦ ?_) (by simp) (fun _ _ hx hy ↦ ?_)
    · by_cases hx0 : x = 0
      · subst hx0; simp
      · have hfx : fV x = μ • x := Module.End.mem_eigenspace_iff.mp hx
        have hμc : μ = c := hEigKey x μ z₀ c hx0 hfx hz₀_ne hz₀_eq
        subst hμc
        exact Subtype.ext_iff.mp hfx
    · rw [Submodule.coe_add, map_add, hx, hy, smul_add]
  obtain ⟨μ₀, hμ₀⟩ := fV.exists_eigenvalue
  obtain ⟨v₀, hv₀_eig, hv₀_ne⟩ := hμ₀.exists_hasEigenvector
  have hv₀_eq : fV v₀ = μ₀ • v₀ := Module.End.mem_genEigenspace_one.mp hv₀_eig
  have hZ_scalar : ∀ z : Z, D_ss (z : N) = c • (z : N) := by
    have hsup : ⨆ ν : K, fZ.eigenspace ν = ⊤ := hfZss.iSup_eigenspace_eq_top
    intro z
    have hz : z ∈ ⨆ ν : K, fZ.eigenspace ν := hsup ▸ Submodule.mem_top
    refine Submodule.iSup_induction (motive := fun z : Z ↦ D_ss (z : N) = c • (z : N))
      _ hz (fun ν y hy ↦ ?_) (by simp) (fun _ _ hx hy ↦ ?_)
    · by_cases hy0 : y = 0
      · subst hy0; simp
      · have hfy : fZ y = ν • y := Module.End.mem_eigenspace_iff.mp hy
        have hμ₀c : μ₀ = c := hEigKey v₀ μ₀ z₀ c hv₀_ne hv₀_eq hz₀_ne hz₀_eq
        have hνc : c = ν := hEigKey v₀ c y ν hv₀_ne (hμ₀c ▸ hv₀_eq) hy0 hfy
        rw [← hνc] at hfy
        exact Subtype.ext_iff.mp hfy
    · rw [Submodule.coe_add, map_add, hx, hy, smul_add]
  rcases eq_or_ne c 0 with rfl | hc0
  · let kerD : LieSubalgebra K N :=
      { carrier := { x : N | D_ss x = 0 }
        zero_mem' := map_zero D_ss
        add_mem' := fun hx hy ↦ by
          simp only [Set.mem_ofPred_eq] at hx hy ⊢
          rw [map_add, hx, hy, add_zero]
        smul_mem' := fun t x hx ↦ by
          simp only [Set.mem_ofPred_eq] at hx ⊢
          rw [map_smul D_ss t x, hx, smul_zero]
        lie_mem' := fun {x y} hx hy ↦ by
          simp only [Set.mem_ofPred_eq] at hx hy ⊢
          rw [D_ss.apply_lie_eq_add, hx, hy, lie_zero, zero_lie, add_zero] }
    have hVle : V ≤ kerD.toSubmodule := fun v hv ↦ by
      simpa [kerD] using hV_scalar ⟨v, hv⟩
    have htop : kerD = ⊤ := by
      refine le_antisymm le_top ?_
      rw [← lieSpan_eq_top_of_sup_derivedSeries_eq_top hWV.symm.codisjoint.eq_top]
      exact LieSubalgebra.lieSpan_le.mpr hVle
    apply hne
    ext x
    have hx : x ∈ kerD := htop ▸ LieSubalgebra.mem_top x
    exact hx
  · let E : ℕ → Submodule K N := fun k ↦ f.eigenspace ((k : K) • c)
    have hE_lie : ∀ j m x y, x ∈ E j → y ∈ E m → ⁅x, y⁆ ∈ E (j + m) := by
      intro j m x y hx hy
      rw [Module.End.mem_eigenspace_iff] at hx hy ⊢
      change D_ss ⁅x, y⁆ = (((j + m : ℕ) : K) • c) • ⁅x, y⁆
      have hx' : D_ss x = ((j : K) • c) • x := hx
      have hy' : D_ss y = ((m : K) • c) • y := hy
      rw [smul_eq_mul, ← smul_smul] at hx' hy'
      rw [D_ss.apply_lie_eq_add, hx', hy', lie_smul, lie_smul, smul_lie, smul_lie,
        smul_smul, smul_smul, ← add_smul, smul_eq_mul]
      congr 1
      push_cast
      ring
    let S_pos : Set ℕ := { k : ℕ | 1 ≤ k ∧ E k ≠ ⊥ }
    have h1mem : 1 ∈ S_pos := by
      refine ⟨le_rfl, ?_⟩
      intro hbot
      have hv0E : (v₀ : N) ∈ E 1 := by
        rw [Module.End.mem_eigenspace_iff]
        simpa [f] using hV_scalar v₀
      rw [hbot, Submodule.mem_bot] at hv0E
      exact hv₀_ne (Subtype.ext hv0E)
    have hSfin : S_pos.Finite := by
      have hinj : Function.Injective (fun k : ℕ ↦ (k : K) • c) := fun j k hjk ↦ by
        simp only [smul_eq_mul, mul_eq_mul_right_iff, hc0, or_false] at hjk
        exact Nat.cast_injective hjk
      refine Set.Finite.subset ((f.finite_hasEigenvalue).preimage hinj.injOn) ?_
      intro k hk
      exact hk.2
    let m : ℕ := hSfin.toFinset.max' ⟨1, hSfin.mem_toFinset.mpr h1mem⟩
    have hm_mem : m ∈ S_pos := hSfin.mem_toFinset.mp (Finset.max'_mem _ _)
    have hm_ge : 1 ≤ m := hm_mem.1
    have hEm_ne : E m ≠ ⊥ := hm_mem.2
    have hE_gt : ∀ k : ℕ, m < k → E k = ⊥ := by
      intro k hk
      by_contra hne_k
      have hk_mem : k ∈ S_pos := ⟨by omega, hne_k⟩
      have hk_le : k ≤ m := Finset.le_max' _ k (hSfin.mem_toFinset.mpr hk_mem)
      omega
    have hbiSup : ∀ (P : N → Prop) {x : N},
        x ∈ (⨆ (k : ℕ) (_ : 1 ≤ k), E k) →
        (∀ k, 1 ≤ k → ∀ z ∈ E k, P z) → P 0 →
        (∀ a b, P a → P b → P (a + b)) → P x := fun P x hx hmem h0 hadd ↦
      Submodule.iSup_induction (motive := P) _ hx
        (fun k z hz ↦ Submodule.iSup_induction (motive := P) _ hz (hmem k) h0 hadd) h0 hadd
    let spanPos : LieSubalgebra K N :=
      { toSubmodule := ⨆ (k : ℕ) (_ : 1 ≤ k), E k
        lie_mem' := by
          intro x y hx hy
          refine hbiSup (fun x ↦ ⁅x, y⁆ ∈ ⨆ (k : ℕ) (_ : 1 ≤ k), E k) hx
            (fun j _ x hx ↦ ?_) (by simp) (fun a b ha hb ↦ by
              rw [add_lie]; exact Submodule.add_mem _ ha hb)
          refine hbiSup (fun y ↦ ⁅x, y⁆ ∈ ⨆ (k : ℕ) (_ : 1 ≤ k), E k) hy
            (fun l hl y hy ↦ ?_) (by simp) (fun a b ha hb ↦ by
              rw [lie_add]; exact Submodule.add_mem _ ha hb)
          exact Submodule.mem_iSup_of_mem (j + l)
            (Submodule.mem_iSup_of_mem (by omega) (hE_lie j l x y hx hy)) }
    have hV_le_span : V ≤ spanPos.toSubmodule := by
      intro v hv
      refine Submodule.mem_iSup_of_mem 1 (Submodule.mem_iSup_of_mem le_rfl ?_)
      rw [Module.End.mem_eigenspace_iff]
      simpa [f] using hV_scalar ⟨v, hv⟩
    have hspan_top : spanPos = ⊤ := by
      refine le_antisymm le_top ?_
      rw [← lieSpan_eq_top_of_sup_derivedSeries_eq_top hWV.symm.codisjoint.eq_top]
      exact LieSubalgebra.lieSpan_le.mpr hV_le_span
    obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hEm_ne
    have hw_cent : w ∈ LieAlgebra.center K N := by
      rw [LieModule.mem_maxTrivSubmodule]
      intro y
      have hy : y ∈ spanPos.toSubmodule := hspan_top ▸ Submodule.mem_top
      refine hbiSup (fun y ↦ ⁅y, w⁆ = 0) hy (fun k hk y hy ↦ ?_) (by simp)
        (fun a b ha hb ↦ by rw [add_lie, ha, hb, add_zero])
      have hbr : ⁅w, y⁆ ∈ E (m + k) := hE_lie m k w y hw_mem hy
      rw [hE_gt (m + k) (by omega), Submodule.mem_bot] at hbr
      rw [← lie_skew y w, hbr, neg_zero]
    have hw_E1 : w ∈ E 1 := by
      rw [Module.End.mem_eigenspace_iff]
      simpa [f] using hZ_scalar ⟨w, hw_cent⟩
    have hm_eq_1 : m = 1 := by
      by_contra hm1
      have hne_eig : ((m : K) • c) ≠ ((1 : ℕ) : K) • c := by
        simp only [smul_eq_mul, Nat.cast_one, one_mul, ne_eq]
        intro h
        apply hm1
        exact Nat.cast_injective (mul_right_cancel₀ hc0 (by simpa using h))
      have hdisj : Disjoint (E m) (E 1) :=
        (f.eigenspaces_iSupIndep ((m : K) • c)).mono_right
          (le_iSup₂_of_le (((1 : ℕ) : K) • c) hne_eig.symm le_rfl)
      exact hw_ne ((Submodule.mem_bot K).mp (hdisj.le_bot ⟨hw_mem, hw_E1⟩))
    have hE1_top : E 1 = ⊤ := by
      refine eq_top_iff.mpr fun x _ ↦ ?_
      have hx : x ∈ spanPos.toSubmodule := hspan_top ▸ Submodule.mem_top
      refine hbiSup (fun x ↦ x ∈ E 1) hx (fun k hk x hx ↦ ?_) (zero_mem _)
        (fun a b ha hb ↦ add_mem ha hb)
      rcases eq_or_ne k 1 with rfl | hk1
      · exact hx
      · have hgt : m < k := by omega
        rw [hE_gt k hgt, Submodule.mem_bot] at hx
        subst hx
        exact zero_mem _
    have hAb : IsLieAbelian N := by
      refine ⟨fun x y ↦ ?_⟩
      have hx : x ∈ E 1 := hE1_top ▸ Submodule.mem_top
      have hy : y ∈ E 1 := hE1_top ▸ Submodule.mem_top
      have hbr : ⁅x, y⁆ ∈ E 2 := hE_lie 1 1 x y hx hy
      rw [hE_gt 2 (by omega), Submodule.mem_bot] at hbr
      exact hbr
    let derivEquivEnd : LieDerivation K N N ≃ₗ⁅K⁆ Module.End K N :=
      { toFun := fun D ↦ D.toLinearMap
        invFun := fun T ↦
          { toLinearMap := T
            leibniz' := fun x y ↦ by
              rw [trivial_lie_zero N N x y, map_zero, trivial_lie_zero N N y (T x),
                trivial_lie_zero N N x (T y), sub_zero] }
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        map_lie' := fun {_ _} ↦ rfl
        left_inv := fun D ↦ by ext x; rfl
        right_inv := fun T ↦ by ext x; rfl }
    have hEndNil : LieRing.IsNilpotent (Module.End K N) :=
      derivEquivEnd.symm.injective.lieAlgebra_isNilpotent
    have hdim_ge : 2 ≤ Module.finrank K N := by
      have hpos : 0 < Module.finrank K N := Module.finrank_pos
      omega
    let b := Module.finBasis K N
    let i0 : Fin (Module.finrank K N) := ⟨0, by omega⟩
    let i1 : Fin (Module.finrank K N) := ⟨1, by omega⟩
    have hi01 : i0 ≠ i1 := fun h ↦ by simp [i0, i1] at h
    let E01 : Module.End K N := b.constr K fun j ↦ if j = i1 then b i0 else 0
    let E10 : Module.End K N := b.constr K fun j ↦ if j = i0 then b i1 else 0
    let H : Module.End K N := ⁅E01, E10⁆
    have hE01_i1 : E01 (b i1) = b i0 := by simp [E01]
    have hE01_i0 : E01 (b i0) = 0 := by simp [E01, hi01]
    have hE10_i0 : E10 (b i0) = b i1 := by simp [E10]
    have hE10_i1 : E10 (b i1) = 0 := by simp [E10, hi01.symm]
    have hHE01 : ⁅H, E01⁆ = (2 : K) • E01 := by
      apply b.ext
      intro j
      change (H (E01 (b j)) - E01 (H (b j))) = (2 : K) • E01 (b j)
      have hH_apply : ∀ k, H (b k) = E01 (E10 (b k)) - E10 (E01 (b k)) := fun _ ↦ rfl
      by_cases hj1 : j = i1
      · subst hj1
        rw [hE01_i1, hH_apply i0, hE10_i0, hE01_i0, map_zero, sub_zero, hE01_i1]
        rw [hH_apply i1, hE10_i1, map_zero, hE01_i1, hE10_i0, zero_sub, map_neg, hE01_i1,
          sub_neg_eq_add, two_smul]
      · by_cases hj0 : j = i0
        · subst hj0
          have hE01j : E01 (b i0) = 0 := hE01_i0
          have hHj : H (b i0) = b i0 := by
            rw [hH_apply i0, hE10_i0, hE01_i0, map_zero, sub_zero, hE01_i1]
          rw [hE01j, map_zero, hHj, hE01_i0, sub_self, smul_zero]
        · have hE01j : E01 (b j) = 0 := by simp [E01, hj1]
          have hE10j : E10 (b j) = 0 := by simp [E10, hj0]
          have hHj : H (b j) = 0 := by rw [hH_apply j, hE01j, hE10j, map_zero, map_zero, sub_zero]
          rw [hE01j, hHj, map_zero, map_zero, sub_self, smul_zero]
    have hlcs_mem : ∀ k : ℕ, (2 : K) ^ k • E01 ∈
        lowerCentralSeries K (Module.End K N) (Module.End K N) k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [LieModule.lowerCentralSeries_succ]
        have hmem : ⁅H, (2 : K) ^ k • E01⁆ ∈
            ⁅(⊤ : LieIdeal K (Module.End K N)),
              lowerCentralSeries K (Module.End K N) (Module.End K N) k⁆ :=
          LieSubmodule.lie_mem_lie (LieSubmodule.mem_top H) ih
        rw [lie_smul, hHE01, smul_smul, ← pow_succ] at hmem
        exact hmem
    obtain ⟨k, hk⟩ := LieModule.IsNilpotent.nilpotent K (Module.End K N) (Module.End K N)
    have h0 : (2 : K) ^ k • E01 = 0 := by
      have hmem := hlcs_mem k
      rw [hk, LieSubmodule.mem_bot] at hmem
      exact hmem
    have h0_apply := DFunLike.congr_fun h0 (b i1)
    rw [LinearMap.smul_apply, hE01_i1, LinearMap.zero_apply, smul_eq_zero] at h0_apply
    have h2pow : (2 : K) ^ k = 0 := h0_apply.resolve_right (b.ne_zero i0)
    have h2 : (2 : K) = 0 := eq_zero_of_pow_eq_zero h2pow
    norm_num at h2

/-- Over a field of characteristic zero, every derivation of a characteristically nilpotent
finite-dimensional Lie algebra `N` with `finrank K N ≠ 1` is a nilpotent endomorphism. -/
theorem forall_isNilpotent_derivation_of_isCharacteristicallyNilpotent {K N : Type*}
    [Field K] [CharZero K] [LieRing N] [LieAlgebra K N]
    [FiniteDimensional K N] [LieRing.IsNilpotent N]
    (hChar : IsCharacteristicallyNilpotent K N) (hdim : Module.finrank K N ≠ 1)
    (D : LieDerivation K N N) :
    IsNilpotent (D : Module.End K N) := by
  let A := AlgebraicClosure K
  rw [isCharacteristicallyNilpotent_iff] at hChar
  have hTopDer : LieRing.IsNilpotent (⊤ : LieIdeal K (LieDerivation K N N)) :=
    (LieEquiv.nilpotent_iff_equiv_nilpotent
      (LieIdeal.topEquiv (R := K) (L := LieDerivation K N N))).mpr hChar
  have hnilA : LieRing.IsNilpotent (A ⊗[K] LieDerivation K N N) := by
    have h := LieIdeal.isNilpotent_baseChange (R := K) (A := A)
      (⊤ : LieIdeal K (LieDerivation K N N))
    rw [LieSubmodule.baseChange_top] at h
    exact (LieEquiv.nilpotent_iff_equiv_nilpotent LieIdeal.topEquiv).mp h
  have hDerNilA : LieRing.IsNilpotent (LieDerivation A (A ⊗[K] N) (A ⊗[K] N)) :=
    (surjective_baseChangeDerivLift (K := K) (A := A) (N := N)).lieAlgebra_isNilpotent
  have hTopN : LieRing.IsNilpotent (⊤ : LieIdeal K N) :=
    (LieEquiv.nilpotent_iff_equiv_nilpotent (LieIdeal.topEquiv (R := K) (L := N))).mpr inferInstance
  have hNnilA : LieRing.IsNilpotent (A ⊗[K] N) := by
    have h := LieIdeal.isNilpotent_baseChange (R := K) (A := A) (⊤ : LieIdeal K N)
    rw [LieSubmodule.baseChange_top] at h
    exact (LieEquiv.nilpotent_iff_equiv_nilpotent LieIdeal.topEquiv).mp h
  have hdimA : Module.finrank A (A ⊗[K] N) ≠ 1 := by
    rw [Module.finrank_baseChange]
    exact hdim
  have hnilDA : IsNilpotent ((D.baseChange A : LieDerivation A (A ⊗[K] N) (A ⊗[K] N)) :
      Module.End A (A ⊗[K] N)) :=
    isNilpotent_end_of_charNilpotent_algClosed hDerNilA hdimA (D.baseChange A)
  have hinj : Function.Injective (Module.End.baseChangeHom K A N) :=
    LinearMap.baseChangeHom_injective K N A
  rw [← IsNilpotent.map_iff hinj]
  change IsNilpotent (D.toLinearMap.baseChange A)
  rw [← LieDerivation.baseChange_toLinearMap]
  exact hnilDA

/-- Over a field of characteristic zero, a characteristically nilpotent Lie algebra `N` of
dimension `≠ 1` admits no nontrivial solvable extensions: every solvable extension is isomorphic
to `N`. -/
theorem equiv_of_isSolvableExtension_of_isCharacteristicallyNilpotent {K N L : Type*}
    [Field K] [CharZero K] [LieRing N] [LieAlgebra K N] [LieRing L] [LieAlgebra K L]
    (hExt : IsSolvableExtension K N L)
    (hChar : IsCharacteristicallyNilpotent K N)
    (hdim : Module.finrank K N ≠ 1) :
    Nonempty (L ≃ₗ⁅K⁆ N) := by
  obtain ⟨⟨hfinL, ⟨φ⟩⟩, _⟩ := id hExt
  let _ : FiniteDimensional K L := hfinL
  have hNfin : FiniteDimensional K N := Module.Finite.equiv φ.toLinearEquiv
  have hNnil : LieRing.IsNilpotent N := φ.symm.injective.lieAlgebra_isNilpotent
  exact equiv_of_isSolvableExtension_of_forall_isNilpotent_derivation hExt
    (forall_isNilpotent_derivation_of_isCharacteristicallyNilpotent hChar hdim)

/-- Any 1-dimensional Lie algebra `N` over a field `K` is characteristically nilpotent
(`IsCharacteristicallyNilpotent K N`), yet admits a 2-dimensional non-abelian solvable extension
not isomorphic to `N`. -/
theorem exists_nontrivial_solvableExtension_of_finrank_eq_one {K : Type u} {N : Type v}
    [Field K] [LieRing N] [LieAlgebra K N] (hdim : Module.finrank K N = 1) :
    IsCharacteristicallyNilpotent K N ∧
      ∃ (L : Type max u v) (_ : LieRing L) (_ : LieAlgebra K L),
        IsSolvableExtension K N L ∧ IsEmpty (L ≃ₗ⁅K⁆ N) := by
  have _ : FiniteDimensional K N := Module.finite_of_finrank_pos (by omega)
  have hAbN : IsLieAbelian N := by
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨v, hv⟩ := finrank_eq_one_iff'.mp hdim
    obtain ⟨a, rfl⟩ := hv.2 x
    obtain ⟨b, rfl⟩ := hv.2 y
    rw [smul_lie, lie_smul, lie_self, smul_zero, smul_zero]
  have hAbDer : IsLieAbelian (LieDerivation K N N) := by
    obtain ⟨v, hv⟩ := finrank_eq_one_iff'.mp hdim
    refine ⟨fun D₁ D₂ ↦ ?_⟩
    ext x
    rw [LieDerivation.commutator_apply]
    obtain ⟨a, rfl⟩ := hv.2 x
    obtain ⟨c₁, hc₁⟩ := hv.2 (D₁ v)
    obtain ⟨c₂, hc₂⟩ := hv.2 (D₂ v)
    change D₁ (D₂ (a • v)) - D₂ (D₁ (a • v)) = 0
    simp only [map_smul, ← hc₁, ← hc₂, smul_smul]
    have hmul : a * c₂ * c₁ = a * c₁ * c₂ := by ring
    rw [hmul, sub_self]
  have hChar : IsCharacteristicallyNilpotent K N := by
    rw [isCharacteristicallyNilpotent_iff]
    infer_instance
  refine ⟨hChar, ?_⟩
  let idDer : LieDerivation K N N :=
    { toLinearMap := LinearMap.id
      leibniz' := fun x y ↦ by
        change (⁅x, y⁆ : N) = ⁅x, y⁆ - ⁅y, x⁆
        rw [trivial_lie_zero N N x y, trivial_lie_zero N N y x, sub_zero] }
  let ψ := idDer.lineHom
  let L := N ⋊⁅ψ⁆ K
  have hAbK : IsLieAbelian K := ⟨fun x y ↦ by rw [Ring.lie_def, mul_comm, sub_self]⟩
  have hSolvK : LieAlgebra.IsSolvable K := LieAlgebra.ofAbelianIsSolvable K
  refine ⟨L, inferInstance, inferInstance, ?_, ⟨fun e ↦ ?_⟩⟩
  · refine ⟨⟨inferInstance, ⟨?_⟩⟩, inferInstance⟩
    let I : LieIdeal K L := (LieAlgebra.SemiDirectSum.projr ψ).ker
    have hI_eq : I = TauCeti.LieAlgebra.nilradical K L := by
      refine le_antisymm ?_ ?_
      · have hAbI : IsLieAbelian I := ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext (by
          have ha0 : a.right = 0 := ha
          have hb0 : b.right = 0 := hb
          ext
          · change ⁅a.left, b.left⁆ + ψ a.right b.left - ψ b.right a.left = 0
            simp [ha0, hb0, trivial_lie_zero N N]
          · change ⁅a.right, b.right⁆ = 0
            rw [ha0, zero_lie])⟩
        have hNilI : LieRing.IsNilpotent I := by
          rw [LieAlgebra.isNilpotent_iff_forall (R := K)]
          intro a
          refine ⟨1, ?_⟩
          refine LinearMap.ext fun b ↦ Subtype.ext ?_
          rw [pow_one, LieAlgebra.ad_apply, hAbI.trivial a b, LinearMap.zero_apply]
        exact LieIdeal.le_nilradical K L I hNilI
      · intro z hz
        obtain ⟨k, hk⟩ := TauCeti.LieAlgebra.isNilpotent_ad_of_mem_nilradical hz
        have had_pow : ∀ (m : ℕ) (u : N),
            (((LieAlgebra.ad K L z : Module.End K L) ^ m)
              (LieAlgebra.SemiDirectSum.inl ψ u)) =
              LieAlgebra.SemiDirectSum.inl ψ (z.right ^ m • u) := by
          intro m
          induction m with
          | zero => intro u; simp
          | succ m ih =>
            intro u
            rw [pow_succ', mul_apply_eq_comp, ih u, LieAlgebra.ad_apply]
            ext
            · change ⁅z.left, z.right ^ m • u⁆ +
                ψ z.right (z.right ^ m • u) - ψ 0 z.left = z.right ^ (m + 1) • u
              rw [map_zero, LieDerivation.coe_zero, Pi.zero_apply, sub_zero,
                trivial_lie_zero N N, zero_add]
              simp only [ψ, LieDerivation.lineHom_apply, LieDerivation.coe_smul, Pi.smul_apply,
                idDer, LieDerivation.mk_coe, LinearMap.id_apply]
              rw [← mul_smul, ← pow_succ']
            · change ⁅z.right, (0 : K)⁆ = 0
              rw [lie_zero]
        obtain ⟨v, hv⟩ := finrank_eq_one_iff'.mp hdim
        have h0 := LinearMap.congr_fun hk (LieAlgebra.SemiDirectSum.inl ψ v)
        rw [had_pow k v, LinearMap.zero_apply] at h0
        have hpowv : z.right ^ k • v = 0 := congrArg LieAlgebra.SemiDirectSum.left h0
        have hpow0 : z.right ^ k = 0 := (smul_eq_zero.mp hpowv).resolve_right hv.1
        exact eq_zero_of_pow_eq_zero hpow0
    let eI : I ≃ₗ⁅K⁆ N :=
      { toFun := fun z ↦ z.1.left
        invFun := fun x ↦ ⟨LieAlgebra.SemiDirectSum.inl ψ x, rfl⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        map_lie' := fun {z₁ z₂} ↦ by
          have hz₁ : z₁.1.right = 0 := z₁.2
          have hz₂ : z₂.1.right = 0 := z₂.2
          change ⁅z₁.1.left, z₂.1.left⁆ + ψ z₁.1.right z₂.1.left -
            ψ z₂.1.right z₁.1.left = ⁅z₁.1.left, z₂.1.left⁆
          simp [hz₁, hz₂]
        left_inv := fun ⟨⟨l, r⟩, hr⟩ ↦ by
          have hr0 : r = 0 := hr
          subst hr0
          rfl
        right_inv := fun _ ↦ rfl }
    let eNI : TauCeti.LieAlgebra.nilradical K L ≃ₗ⁅K⁆ I :=
      { toFun := fun z ↦ ⟨z.1, by rw [hI_eq]; exact z.2⟩
        invFun := fun z ↦ ⟨z.1, by rw [← hI_eq]; exact z.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        map_lie' := fun {_ _} ↦ rfl
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext rfl }
    exact eNI.trans eI
  · have h2 : Module.finrank K L = 2 := by
      rw [(LieAlgebra.SemiDirectSum.toProdl ψ).finrank_eq, Module.finrank_prod,
        hdim, Module.finrank_self]
    have heq := e.toLinearEquiv.finrank_eq
    omega

/-- Over any field `K`, there exists a 1-dimensional abelian Lie algebra `N` that is
characteristically nilpotent (`IsCharacteristicallyNilpotent K N`) yet admits a 2-dimensional
non-abelian solvable extension not isomorphic to `N`. -/
theorem exists_nontrivial_solvableExtension_baseField (K : Type u) [Field K] :
    ∃ (N : Type u) (_ : LieRing N) (_ : LieAlgebra K N),
      Module.finrank K N = 1 ∧ IsCharacteristicallyNilpotent K N ∧
        ∃ (L : Type u) (_ : LieRing L) (_ : LieAlgebra K L),
          IsSolvableExtension K N L ∧ IsEmpty (L ≃ₗ⁅K⁆ N) :=
  ⟨K, inferInstance, inferInstance, Module.finrank_self K,
    exists_nontrivial_solvableExtension_of_finrank_eq_one (K := K) (N := K)
      (Module.finrank_self K)⟩

end CharacteristicallyNilpotent

end Papers.arxiv_2203_10271

end
