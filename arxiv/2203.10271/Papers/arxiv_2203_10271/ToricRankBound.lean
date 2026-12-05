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
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2203_10271.Defs
public import TauCeti.Algebra.Lie.Nilradical
public import TauCeti.Algebra.Lie.SemiDirect.Basic

import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.IdealOperations
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.Semisimple.Basic
import Mathlib.Algebra.Lie.Weights.Basic
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Papers.arxiv_2203_10271.ExactExtensions
import Papers.arxiv_2203_10271.MalcevSplitting
import Papers.arxiv_2203_10271.Structure
import TauCeti.Algebra.Lie.Basic
import TauCeti.Algebra.Lie.HighestWeight.CompleteReducibility
import TauCeti.Algebra.Lie.Killing.JordanDecomposition.Representation
import TauCeti.Algebra.Lie.LeviDecomposition.Solvable
import TauCeti.Algebra.Lie.Reductive.Basic
import TauCeti.Algebra.Lie.Sl2.Basic
import TauCeti.Algebra.Lie.Sl2.Killing
import TauCeti.Algebra.Lie.Solvable.Basic
import TauCeti.Algebra.Lie.Solvable.Derived
import TauCeti.LinearAlgebra.Eigenspace.Semisimple

/-!
# Toric Rank Bound for Quotients by the Nilradical

This module formalizes Theorem 1 of V. V. Gorbatsevich, *On maximal extensions of nilpotent Lie
algebras* (`arXiv:2203.10271v1`), bounding the toric rank of $L / N$ by $\dim(N / [N, N])$ for
exact finite-dimensional Lie algebras $L$ with nilradical $N$ over an algebraically closed field of
characteristic zero, together with its specialization to solvable Lie algebras.

## Main results

* `Papers.arxiv_2203_10271.toricRank_quotient_nilradical_le`: Theorem 1 of Gorbatsevich
  (`arXiv:2203.10271v1`), proving $r_t(L / N) \le \dim(N / [N, N])$ for any exact
  finite-dimensional Lie algebra $L$ with nilradical $N$ over an algebraically closed field of
  characteristic zero.
* `Papers.arxiv_2203_10271.finrank_quotient_nilradical_le_of_isSolvable`: the solvable
  specialization of Theorem 1, proving $\dim(L / N) \le \dim(N / [N, N])$ for any
  finite-dimensional solvable Lie algebra $L$ with nilradical $N$ over an algebraically closed
  field of characteristic zero.

## Source correspondence

* Section 2, Theorem 1 of Gorbatsevich (`arXiv:2203.10271v1`,
  `main.tex`, lines 75–93): reductivity of $L / N$, the toric rank
  bound $r_t(L / N) \le \dim(N / [N, N])$ via Malcev splittings and weight decompositions of
  $N / [N, N]$, and the solvable case.

## Formalization Notes

None for the results in this module.
-/

public section

namespace Papers.arxiv_2203_10271

open LieAlgebra LieModule Module
open scoped DirectSum

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

/-! ### Private linear-algebraic and Lie-algebraic helpers -/

private theorem finiteDimensional_lieDerivation {K N : Type*} [Field K]
    [LieRing N] [LieAlgebra K N] [FiniteDimensional K N] :
    FiniteDimensional K (LieDerivation K N N) :=
  FiniteDimensional.of_injective
    { toFun := fun D : LieDerivation K N N ↦ (D : Module.End K N)
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ LieDerivation.ext fun x ↦ LinearMap.congr_fun h x)

private theorem isSemisimple_of_lieEquiv_toric {K A B : Type*} [CommRing K]
    [LieRing A] [LieAlgebra K A] [LieRing B] [LieAlgebra K B]
    (e : A ≃ₗ⁅K⁆ B) [LieAlgebra.IsSemisimple K A] : LieAlgebra.IsSemisimple K B := by
  let _ : LieAlgebra.IsSemisimple K A := inferInstance
  let φ : LieIdeal K A ≃o LieIdeal K B :=
    { toFun := fun J ↦ J.map e.toLieHom, invFun := fun J ↦ J.comap e.toLieHom
      left_inv := fun J ↦ LieSubmodule.ext _ _ fun x ↦ ⟨fun hx ↦ by
        obtain ⟨y, hy⟩ := LieIdeal.mem_map_of_surjective e.surjective hx
        exact e.injective hy ▸ y.2, fun hx ↦ LieIdeal.mem_map hx⟩
      right_inv := fun J ↦ LieSubmodule.ext _ _ fun x ↦ ⟨fun hx ↦ by
        obtain ⟨y, hy⟩ := LieIdeal.mem_map_of_surjective e.surjective hx; exact hy ▸ y.2,
        fun hx ↦ (e.apply_symm_apply x) ▸ LieIdeal.mem_map (f := e.toLieHom) (by
          have h : e (e.symm x) ∈ J := by rwa [e.apply_symm_apply]
          exact h)⟩
      map_rel_iff' := fun {J₁ J₂} ↦ ⟨fun h x hx ↦ by
        obtain ⟨y, hy⟩ := LieIdeal.mem_map_of_surjective e.surjective (h (LieIdeal.mem_map hx))
        exact e.injective hy ▸ y.2, fun h ↦ LieIdeal.map_mono h⟩ }
  have hatom : {J : LieIdeal K B | IsAtom J} = φ '' {J : LieIdeal K A | IsAtom J} := by
    ext J; exact ⟨fun hJ ↦ ⟨φ.symm J, (φ.symm.isAtom_iff J).mpr hJ, φ.apply_symm_apply J⟩,
      by rintro ⟨J₀, hJ₀, rfl⟩; exact (φ.isAtom_iff J₀).mpr hJ₀⟩
  refine ⟨le_antisymm le_top ?_, ?_, fun J hJ hAb ↦ ?_⟩
  · rw [← φ.map_top, ← LieAlgebra.IsSemisimple.sSup_atoms_eq_top (R := K) (L := A),
      ← φ.le_symm_apply]
    exact sSup_le fun J₀ hJ₀ ↦ (φ.le_symm_apply).mpr (le_sSup (hatom ▸ ⟨J₀, hJ₀, rfl⟩))
  · rw [hatom]; rintro _ ⟨J₀, hJ₀, rfl⟩
    refine disjoint_iff.mpr (le_bot_iff.mp ?_)
    rw [← φ.map_bot, ← (LieAlgebra.IsSemisimple.sSupIndep_isAtom hJ₀).eq_bot, φ.map_inf]
    refine inf_le_inf_left _ (sSup_le ?_)
    rintro _ ⟨⟨J₁, hJ₁, rfl⟩, hne⟩; exact φ.monotone (le_sSup ⟨hJ₁, fun h ↦ hne (congrArg φ h)⟩)
  · refine LieAlgebra.IsSemisimple.non_abelian_of_isAtom
      (φ.symm J) ((φ.symm.isAtom_iff J).mpr hJ) ?_
    let ψ₀ : φ.symm J ≃ₗ⁅K⁆ J :=
      { toFun := fun x ↦ ⟨e x.1, x.2⟩
        invFun := fun y ↦ ⟨e.symm y.1, by
          change e (e.symm y.1) ∈ J; rw [e.apply_symm_apply]; exact y.2⟩
        map_add' := fun _ _ ↦ Subtype.ext (e.map_add _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (e.map_smul _ _)
        map_lie' := fun {_ _} ↦ Subtype.ext (e.map_lie _ _)
        left_inv := fun _ ↦ Subtype.ext (e.symm_apply_apply _)
        right_inv := fun _ ↦ Subtype.ext (e.apply_symm_apply _) }
    exact (lie_abelian_iff_equiv_lie_abelian ψ₀).mpr hAb

private theorem eq_zero_of_isSemisimple_of_isNilpotent {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {f : Module.End K V}
    (hss : f.IsSemisimple) (hnil : IsNilpotent f) : f = 0 := by
  classical
  by_contra hne; obtain ⟨n, hn⟩ := hnil
  have hker_ne : LinearMap.ker f ≠ ⊤ := fun htop ↦ hne (LinearMap.ker_eq_top.mp htop)
  obtain ⟨W, hW_inv, hW_compl⟩ := Module.End.isSemisimple_iff.mp hss (LinearMap.ker f)
    (fun x hx ↦ by
      rw [Submodule.mem_comap, LinearMap.mem_ker]; rw [LinearMap.mem_ker] at hx; rw [hx, map_zero])
  have hW_ne : W ≠ ⊥ := fun hbot ↦ hker_ne (by
    have h := hW_compl.codisjoint.eq_top; rwa [hbot, sup_bot_eq] at h)
  obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne
  have hpow_mem : ∀ m : ℕ, (f ^ m) w ∈ W := fun m ↦ by
    induction m with
    | zero => exact hwW
    | succ m ih => rw [pow_succ', mul_apply_eq_comp]; exact hW_inv ih
  have hex : ∃ m : ℕ, (f ^ m) w = 0 := ⟨n, by simp [hn]⟩
  let m₀ := Nat.find hex; have hm₀ : (f ^ m₀) w = 0 := Nat.find_spec hex
  cases hm₀_eq : m₀ with
  | zero => rw [hm₀_eq, pow_zero, one_apply_eq_self] at hm₀; exact hw0 hm₀
  | succ k =>
    have hk_ne : (f ^ k) w ≠ 0 := Nat.find_min hex (show k < m₀ by omega)
    have hk_ker : (f ^ k) w ∈ LinearMap.ker f := by
      rw [LinearMap.mem_ker, ← mul_apply_eq_comp, ← pow_succ', ← hm₀_eq]; exact hm₀
    exact hk_ne ((Submodule.mem_bot _).mp (hW_compl.disjoint.le_bot ⟨hk_ker, hpow_mem k⟩))

private theorem derivedSeries_one_invariant_of_derivation {K N : Type*} [CommRing K]
    [LieRing N] [LieAlgebra K N] (D : LieDerivation K N N)
    {x : N} (hx : x ∈ (derivedSeries K N 1).toSubmodule) :
    D x ∈ (derivedSeries K N 1).toSubmodule := by
  change x ∈ ⁅(⊤ : LieIdeal K N), (⊤ : LieIdeal K N)⁆ at hx
  change D x ∈ ⁅(⊤ : LieIdeal K N), (⊤ : LieIdeal K N)⁆
  rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hx
  refine Submodule.span_induction
    (p := fun y _ ↦ D y ∈ ⁅(⊤ : LieIdeal K N), (⊤ : LieIdeal K N)⁆)
    (fun _ h ↦ ?_) (by rw [map_zero]; exact zero_mem _)
    (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
    (fun t _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ t ha) hx
  rcases h with ⟨a, -, b, -, rfl⟩; rw [D.apply_lie_eq_add]
  exact add_mem (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _))
    (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _))

private theorem eq_zero_of_derivation_isSemisimple_of_add_ad_isNilpotent {K N : Type*} [Field K]
    [LieRing N] [LieAlgebra K N] [LieRing.IsNilpotent N]
    (D : LieDerivation K N N) (hDss : Module.End.IsSemisimple (D : Module.End K N))
    (n : N) (hnil : IsNilpotent ((LieAlgebra.ad K N n : Module.End K N) + (D : Module.End K N))) :
    D = 0 := by
  classical
  let W : Submodule K N := (derivedSeries K N 1).toSubmodule
  obtain ⟨V, hV_inv, hWV⟩ := Module.End.isSemisimple_iff.mp hDss W
    (fun _ hx ↦ derivedSeries_one_invariant_of_derivation D hx)
  let D_V : Module.End K V := (D : Module.End K N).restrict hV_inv
  let πV : N →ₗ[K] V := V.projectionOnto W hWV.symm
  have hDV_nil : IsNilpotent D_V := by
    let g : Module.End K N := (LieAlgebra.ad K N n : Module.End K N) + (D : Module.End K N)
    have hπ_step : ∀ x : N, πV (g x) = D_V (πV x) := by
      intro x
      obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.mp
        (hWV.symm.codisjoint.eq_top ▸ Submodule.mem_top : x ∈ V ⊔ W)
      have hnv : ⁅n, v⁆ ∈ W :=
        LieSubmodule.lie_mem_lie (LieSubmodule.mem_top n) (LieSubmodule.mem_top v)
      have hgw : g w ∈ W := W.add_mem
        (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top n) (LieSubmodule.mem_top w))
        (derivedSeries_one_invariant_of_derivation D hw)
      have hdecomp : g (v + w) = D v + (⁅n, v⁆ + g w) := by
        have hDv : (D : Module.End K N) v = D v := rfl
        simp only [g, map_add, LinearMap.add_apply, LieAlgebra.ad_apply, hDv]; abel
      rw [hdecomp, map_add πV, Submodule.projectionOnto_apply_left hWV.symm ⟨D v, hV_inv hv⟩,
        Submodule.projectionOnto_apply_right hWV.symm ⟨⁅n, v⁆ + g w, W.add_mem hnv hgw⟩,
        add_zero, map_add πV, Submodule.projectionOnto_apply_left hWV.symm ⟨v, hv⟩,
        Submodule.projectionOnto_apply_right hWV.symm ⟨w, hw⟩, add_zero]; rfl
    have hπ_iter : ∀ (k : ℕ) (v : V), (D_V ^ k) v = πV ((g ^ k) (v : N)) := fun k ↦ by
      induction k with
      | zero => intro v; simp [πV, Submodule.projectionOnto_apply_left hWV.symm v]
      | succ k ih =>
        intro v
        rw [pow_succ', mul_apply_eq_comp, ih v, ← hπ_step, ← mul_apply_eq_comp, ← pow_succ']
    obtain ⟨k, hk⟩ := hnil
    exact ⟨k, LinearMap.ext fun v ↦ by
      rw [hπ_iter k v, hk, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]⟩
  have hDV_zero : D_V = 0 := eq_zero_of_isSemisimple_of_isNilpotent (hDss.restrict _) hDV_nil
  let kerD : LieSubalgebra K N :=
    { carrier := { x : N | D x = 0 }, zero_mem' := map_zero D
      add_mem' := fun hx hy ↦ by
        simp only [Set.mem_ofPred_eq] at hx hy ⊢; rw [map_add, hx, hy, add_zero]
      smul_mem' := fun t x hx ↦ by
        simp only [Set.mem_ofPred_eq] at hx ⊢; rw [map_smul, hx, smul_zero]
      lie_mem' := fun {x y} hx hy ↦ by
        simp only [Set.mem_ofPred_eq] at hx hy ⊢
        rw [D.apply_lie_eq_add, hx, hy, lie_zero, zero_lie, add_zero] }
  have htop : kerD = ⊤ := le_antisymm le_top
    ((lieSpan_eq_top_of_sup_derivedSeries_eq_top hWV.symm.codisjoint.eq_top) ▸
      LieSubalgebra.lieSpan_le.mpr fun v hv ↦
        congrArg Subtype.val (LinearMap.congr_fun hDV_zero ⟨v, hv⟩))
  exact LieDerivation.ext fun x ↦ by
    have hx : x ∈ (⊤ : LieSubalgebra K N) := LieSubalgebra.mem_top x; rwa [← htop] at hx

private theorem isSemisimple_add_of_commute {K V : Type*} [Field K] [IsAlgClosed K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {f g : Module.End K V} (hcomm : Commute f g)
    (hf : f.IsSemisimple) (hg : g.IsSemisimple) : (f + g).IsSemisimple := by
  refine TauCeti.isSemisimple_of_iSup_eigenspace_eq_top (le_antisymm le_top ?_)
  rw [← hf.iSup_eigenspace_eq_top]
  refine iSup_le fun μ v hv ↦ ?_
  have hEinv : ∀ x ∈ f.eigenspace μ, g x ∈ f.eigenspace μ := fun x hx ↦ by
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    calc f (g x) = (g * f) x := by rw [← hcomm.eq]; rfl
      _ = μ • g x := by change g (f x) = _; rw [hx, map_smul]
  have hv' : (⟨v, hv⟩ : f.eigenspace μ) ∈ ⨆ ν : K, Module.End.eigenspace (g.restrict hEinv) ν :=
    (hg.restrict hEinv).iSup_eigenspace_eq_top ▸ Submodule.mem_top
  refine Submodule.iSup_induction
    (motive := fun x : f.eigenspace μ ↦ (x : V) ∈ ⨆ lam : K, (f + g).eigenspace lam) _ hv'
    (fun ν x hx ↦ ?_) (by simp) (fun _ _ ha hb ↦ by rw [Submodule.coe_add]; exact add_mem ha hb)
  refine Submodule.mem_iSup_of_mem (μ + ν) ?_
  rw [Module.End.mem_eigenspace_iff] at hx ⊢
  have hfx : f (x : V) = μ • (x : V) := Module.End.mem_eigenspace_iff.mp x.2
  have hgx : g (x : V) = ν • (x : V) := congrArg Subtype.val hx
  simp only [LinearMap.add_apply, hfx, hgx, add_smul]

private abbrev lieModuleOfEnd {K L M : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] (ρ : L →ₗ⁅K⁆ Module.End K M) :
    let _ : LieRingModule L M := LieRingModule.compLieHom M ρ
    LieModule K L M :=
  let _ : LieRingModule L M := LieRingModule.compLieHom M ρ
  { smul_lie := fun c x v ↦ by
      change (ρ (c • x)) v = (c • ρ x) v; exact LinearMap.congr_fun (ρ.map_smul c x) v
    lie_smul := fun c x v ↦ by
      change (ρ x) (c • v) = c • (ρ x) v; exact (ρ x).map_smul c v }

private theorem finrank_le_of_abelian_semisimple_end {K T V : Type*} [Field K] [IsAlgClosed K]
    [LieRing T] [LieAlgebra K T] [IsLieAbelian T]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ρ : T →ₗ⁅K⁆ Module.End K V) (hinj : Function.Injective ρ)
    (hss : ∀ x : T, (ρ x).IsSemisimple) : Module.finrank K T ≤ Module.finrank K V := by
  classical
  let _ : LieRingModule T V := LieRingModule.compLieHom V ρ
  let _ : LieModule K T V := lieModuleOfEnd ρ
  let ι := LieModule.Weight K T V
  let W : ι → Submodule K V := fun χ ↦ (LieModule.weightSpace V χ).toSubmodule
  have hgen_eq : ∀ χ : ι, LieModule.genWeightSpace V χ = LieModule.weightSpace V χ := fun χ ↦
    le_antisymm (fun v hv ↦ (LieModule.mem_weightSpace χ v).mpr fun x ↦ by
      have hss_x : (LieModule.toEnd K T V x).IsSemisimple := hss x
      have hvx : v ∈ (LieModule.toEnd K T V x).maxGenEigenspace (χ x) :=
        (Module.End.mem_maxGenEigenspace _ _ v).mpr ((LieModule.mem_genWeightSpace V χ v).mp hv x)
      rwa [hss_x.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace (χ x),
        Module.End.mem_eigenspace_iff] at hvx) (LieModule.weightSpace_le_genWeightSpace V χ)
  have hW_top : ⨆ χ : ι, W χ = ⊤ := by
    have h0 := LieModule.iSup_genWeightSpace_eq_top' K T V
    simp_rw [hgen_eq] at h0; rw [← LieSubmodule.iSup_toSubmodule, h0, LieSubmodule.top_toSubmodule]
  have hW_indep : iSupIndep W := by
    have h0 := LieModule.iSupIndep_genWeightSpace' (R := K) (L := T) (M := V)
    simp_rw [hgen_eq] at h0; rw [iSupIndep_def] at h0 ⊢; intro χ
    have h1 := disjoint_iff.mp (h0 χ)
    rw [← LieSubmodule.toSubmodule_inj, LieSubmodule.inf_toSubmodule,
      LieSubmodule.iSup_toSubmodule, LieSubmodule.bot_toSubmodule] at h1
    rw [disjoint_iff]; simpa [W] using h1
  have hW_ne : ∀ χ : ι, W χ ≠ ⊥ := fun χ hbot ↦ LieModule.Weight.genWeightSpace_ne_bot V χ (by
    rw [hgen_eq, ← LieSubmodule.toSubmodule_inj, LieSubmodule.bot_toSubmodule]; exact hbot)
  choose v hv_mem hv_ne using fun χ : ι ↦ Submodule.exists_mem_ne_zero_of_ne_bot (hW_ne χ)
  have hli : LinearIndependent K v := hW_indep.linearIndependent W hv_mem hv_ne
  have hfin_ι : Finite ι := hli.finite
  let _ : Fintype ι := Fintype.ofFinite ι
  let ev : T →ₗ[K] (ι → K) :=
    { toFun := fun x χ ↦ χ x, map_add' := fun _ _ ↦ funext fun χ ↦ map_add χ _ _,
      map_smul' := fun _ _ ↦ funext fun χ ↦ map_smul χ _ _ }
  have hev_inj : Function.Injective ev := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro x hx; rw [Submodule.mem_bot]
    apply hinj; rw [map_zero]; ext u
    refine Submodule.iSup_induction (motive := fun u : V ↦ ρ x u = 0)
      _ (hW_top ▸ Submodule.mem_top) (fun χ w hw ↦ ?_) (by simp)
      (fun _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
    have hw_eig : LieModule.toEnd K T V x w = χ x • w := (LieModule.mem_weightSpace χ w).mp hw x
    have hxχ : χ x = 0 := congrFun (LinearMap.mem_ker.mp hx) χ
    have hρw : ρ x w = χ x • w := hw_eig
    rw [hρw, hxχ, zero_smul]
  calc Module.finrank K T ≤ Module.finrank K (ι → K) :=
        LinearMap.finrank_le_finrank_of_injective hev_inj
    _ = Fintype.card ι := Module.finrank_pi K
    _ ≤ Module.finrank K V := hli.fintype_card_le_finrank

private noncomputable def lieQuotEquivRange {K A B : Type*} [Field K]
    [LieRing A] [LieAlgebra K A] [LieRing B] [LieAlgebra K B]
    (f : A →ₗ⁅K⁆ B) (hsurj : Function.Surjective f) : (A ⧸ f.ker) ≃ₗ⁅K⁆ B :=
  (LieHom.quotKerEquivRange f).trans
    ((LieEquiv.ofEq f.range ⊤ (congrArg SetLike.coe ((LieHom.range_eq_top f).mpr hsurj))).trans
      LieSubalgebra.topEquiv)

private noncomputable def lieQuotEquivOfEquiv {K A B : Type*} [Field K]
    [LieRing A] [LieAlgebra K A] [LieRing B] [LieAlgebra K B]
    (I : LieIdeal K A) (J : LieIdeal K B) (e : A ≃ₗ⁅K⁆ B)
    (hIJ : I.map e.toLieHom = J) : (A ⧸ I) ≃ₗ⁅K⁆ (B ⧸ J) :=
  let φ : A →ₗ⁅K⁆ B ⧸ J := J.mkQ.comp e.toLieHom
  have hker : φ.ker = I := by
    ext x; simp only [φ, LieHom.mem_ker, LieHom.comp_apply, LieIdeal.mkQ_eq_zero, ← hIJ]
    exact ⟨fun hx ↦ by
      obtain ⟨y, hy⟩ := LieIdeal.mem_map_of_surjective e.surjective hx
      exact e.injective hy ▸ y.2, fun hx ↦ LieIdeal.mem_map hx⟩
  hker ▸ lieQuotEquivRange φ (J.surjective_mkQ.comp e.surjective)

private def lieSubalgebraSup {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    (S T : LieSubalgebra K L) (hcomm : ∀ t ∈ T, ∀ s ∈ S, ⁅t, s⁆ = 0) : LieSubalgebra K L where
  toSubmodule := S.toSubmodule ⊔ T.toSubmodule
  lie_mem' {a b} ha hb := by
    obtain ⟨s₁, hs₁, t₁, ht₁, rfl⟩ := Submodule.mem_sup.mp ha
    obtain ⟨s₂, hs₂, t₂, ht₂, rfl⟩ := Submodule.mem_sup.mp hb
    have hbr : ⁅s₁ + t₁, s₂ + t₂⁆ = ⁅s₁, s₂⁆ + ⁅t₁, t₂⁆ := by
      rw [add_lie, lie_add, lie_add, hcomm t₁ ht₁ s₂ hs₂,
        ← lie_skew s₁ t₂, hcomm t₂ ht₂ s₁ hs₁]; abel
    rw [hbr]; exact Submodule.add_mem _ (Submodule.mem_sup_left (S.lie_mem hs₁ hs₂))
      (Submodule.mem_sup_right (T.lie_mem ht₁ ht₂))

/-! ### Theorem 1: Toric rank bound for exact and solvable extensions -/

section ToricRankBound

private theorem exists_invariant_compl_derivedSeries_one {K M : Type*} [Field K] [CharZero K]
    [IsAlgClosed K] [LieRing M] [LieAlgebra K M] [FiniteDimensional K M]
    (N_M : LieIdeal K M) (S_M T_M : LieSubalgebra K M)
    [LieAlgebra.IsSemisimple K S_M] [IsLieAbelian T_M]
    (hcomm : ∀ t ∈ T_M, ∀ s ∈ S_M, ⁅t, s⁆ = 0)
    (hT_ss : ∀ t ∈ T_M, (LieAlgebra.ad K M t).IsSemisimple) :
    ∃ V : Submodule K N_M, IsCompl (derivedSeries K N_M 1).toSubmodule V ∧
      (∀ s ∈ S_M, ∀ v ∈ V, (⟨⁅s, (v : M)⁆, N_M.lie_mem v.2⟩ : N_M) ∈ V) ∧
      (∀ t ∈ T_M, ∀ v ∈ V, (⟨⁅t, (v : M)⁆, N_M.lie_mem v.2⟩ : N_M) ∈ V) := by
  classical
  let mkAd : ∀ (A : LieSubalgebra K M), A →ₗ⁅K⁆ Module.End K N_M := fun A ↦
    { toFun := fun a ↦ (LieAlgebra.ad K M (a : M)).restrict (fun x hx ↦ N_M.lie_mem hx)
      map_add' := fun _ _ ↦ by ext x; exact add_lie _ _ _
      map_smul' := fun _ _ ↦ by ext x; exact smul_lie _ _ _
      map_lie' := fun {a₁ a₂} ↦ by
        ext x; rw [LieRing.of_associative_ring_bracket]
        change ⁅⁅(a₁ : M), (a₂ : M)⁆, (x : M)⁆ =
          ⁅(a₁ : M), ⁅(a₂ : M), (x : M)⁆⁆ - ⁅(a₂ : M), ⁅(a₁ : M), (x : M)⁆⁆
        rw [leibniz_lie]; abel }
  let ρT := mkAd T_M; let ρS := mkAd S_M
  let _ : LieRingModule T_M N_M := LieRingModule.compLieHom N_M ρT
  let _ : LieModule K T_M N_M := lieModuleOfEnd ρT
  have hρT_ss : ∀ t : T_M, (LieModule.toEnd K T_M N_M t).IsSemisimple := fun t ↦
    (hT_ss t.1 t.2).restrict fun _ hx ↦ N_M.lie_mem hx
  let ι := LieModule.Weight K T_M N_M
  let W : ι → Submodule K N_M := fun χ ↦ (LieModule.weightSpace N_M χ).toSubmodule
  have hgen_eq : ∀ χ : T_M → K, LieModule.genWeightSpace N_M χ = LieModule.weightSpace N_M χ :=
    fun χ ↦ le_antisymm (fun v hv ↦ (LieModule.mem_weightSpace χ v).mpr fun t ↦ by
      have hvt : v ∈ (LieModule.toEnd K T_M N_M t).maxGenEigenspace (χ t) :=
        (Module.End.mem_maxGenEigenspace _ _ v).mpr ((LieModule.mem_genWeightSpace N_M χ v).mp hv t)
      rwa [(hρT_ss t).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace (χ t),
        Module.End.mem_eigenspace_iff] at hvt) (LieModule.weightSpace_le_genWeightSpace N_M χ)
  have hW_top : ⨆ χ : ι, W χ = ⊤ := by
    have h0 := LieModule.iSup_genWeightSpace_eq_top' K T_M N_M
    simp_rw [hgen_eq] at h0; rw [← LieSubmodule.iSup_toSubmodule, h0, LieSubmodule.top_toSubmodule]
  have hW_indep : iSupIndep W := by
    have h0 := LieModule.iSupIndep_genWeightSpace' (R := K) (L := T_M) (M := N_M)
    simp_rw [hgen_eq] at h0; rw [iSupIndep_def] at h0 ⊢; intro χ
    have h1 := disjoint_iff.mp (h0 χ)
    rw [← LieSubmodule.toSubmodule_inj, LieSubmodule.inf_toSubmodule,
      LieSubmodule.iSup_toSubmodule, LieSubmodule.bot_toSubmodule] at h1
    rw [disjoint_iff]; simpa [W] using h1
  let D_NM : Submodule K N_M := (derivedSeries K N_M 1).toSubmodule
  have hD_inv : ∀ (A : LieSubalgebra K M) (a : A) (d : N_M), d ∈ D_NM → mkAd A a d ∈ D_NM := by
    intro A a d hd
    let da : LieDerivation K N_M N_M :=
      { toFun := mkAd A a, map_add' := fun _ _ ↦ map_add _ _ _
        map_smul' := fun _ _ ↦ map_smul _ _ _
        leibniz' := fun x y ↦ Subtype.ext (by
          change ⁅(a : M), ⁅(x : M), (y : M)⁆⁆ =
            ⁅(x : M), ⁅(a : M), (y : M)⁆⁆ - ⁅(y : M), ⁅(a : M), (x : M)⁆⁆
          rw [leibniz_lie, add_comm, ← lie_skew (y : M) ⁅(a : M), (x : M)⁆, sub_neg_eq_add]) }
    exact derivedSeries_one_invariant_of_derivation da hd
  let D_sub : LieSubmodule K T_M N_M := { D_NM with lie_mem := fun {t d} hd ↦ hD_inv T_M t d hd }
  have hD_eq : D_NM = ⨆ χ : ι, D_NM ⊓ W χ := by
    refine le_antisymm (fun d hd ↦ ?_) (iSup_le fun _ ↦ inf_le_left)
    have hd' : (⟨d, hd⟩ : D_sub) ∈
        (⨆ i : LieModule.Weight K T_M D_sub, LieModule.genWeightSpace D_sub i).toSubmodule := by
      have htop : (⨆ i : LieModule.Weight K T_M D_sub, LieModule.genWeightSpace D_sub i) = ⊤ :=
        LieModule.iSup_genWeightSpace_eq_top' K T_M D_sub
      rw [htop]; exact LieSubmodule.mem_top _
    rw [LieSubmodule.iSup_toSubmodule] at hd'
    refine Submodule.iSup_induction
      (motive := fun y : D_sub ↦ (y : N_M) ∈ ⨆ χ : ι, D_NM ⊓ W χ) _ hd'
      (fun χ₀ y hy ↦ ?_) (zero_mem _) (fun _ _ ha hb ↦ add_mem ha hb)
    by_cases hy0 : y = 0
    · subst hy0; exact zero_mem _
    · have hyN : (y : N_M) ∈ LieModule.weightSpace N_M χ₀.1 := by
        rw [← hgen_eq χ₀.1]
        refine (LieModule.mem_genWeightSpace N_M χ₀.1 (y : N_M)).mpr fun t ↦ ?_
        obtain ⟨k, hk⟩ := (LieModule.mem_genWeightSpace D_sub χ₀ y).mp hy t
        let fN : Module.End K N_M := LieModule.toEnd K T_M N_M t - χ₀.1 t • LinearMap.id
        let fD : Module.End K D_sub := LieModule.toEnd K T_M D_sub t - χ₀.1 t • LinearMap.id
        have hiter : ∀ m : ℕ, (fN ^ m) (y : N_M) = (((fD ^ m) y : D_sub) : N_M) := fun m ↦ by
          induction m with
          | zero => rfl
          | succ m ih => rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', mul_apply_eq_comp]; rfl
        refine ⟨k, ?_⟩
        have hfk : (fD ^ k) y = 0 := hk
        exact (hiter k).trans (by rw [hfk, ZeroMemClass.coe_zero])
      have hχ_ne : LieModule.weightSpace N_M χ₀.1 ≠ ⊥ := fun hbot ↦ hy0 (Subtype.ext (by
        have hy0' : (y : N_M) = 0 := by
          rw [← LieSubmodule.mem_bot (R := K) (L := T_M), ← hbot]; exact hyN
        exact hy0'))
      have hχ_gen : LieModule.genWeightSpace N_M χ₀.1 ≠ ⊥ := by rwa [hgen_eq]
      exact Submodule.mem_iSup_of_mem (⟨χ₀.1, hχ_gen⟩ : ι) ⟨(y.2 : (y : N_M) ∈ D_NM), hyN⟩
  have hW_S : ∀ (χ : ι) (s : S_M) (w : N_M), w ∈ W χ → ρS s w ∈ W χ := by
    intro χ s w hw
    change w ∈ LieModule.weightSpace N_M χ.1 at hw
    change ρS s w ∈ LieModule.weightSpace N_M χ.1
    rw [LieModule.mem_weightSpace] at hw ⊢
    intro t; ext
    have hwt : (⁅(t : M), (w : M)⁆ : M) = (χ t • w : N_M) :=
      congrArg Subtype.val (hw t)
    change ⁅(t : M), ⁅(s : M), (w : M)⁆⁆ = (χ t • ρS s w : N_M)
    rw [leibniz_lie, hcomm t.1 t.2 s.1 s.2, zero_lie, zero_add, hwt]
    change ⁅(s : M), χ t • (w : M)⁆ = χ t • ⁅(s : M), (w : M)⁆
    rw [lie_smul]
  let ρS_W : ∀ χ : ι, S_M →ₗ⁅K⁆ Module.End K (W χ) := fun χ ↦
    { toFun := fun s ↦ (ρS s).restrict (hW_S χ s)
      map_add' := fun s₁ s₂ ↦ by
        ext w; exact congrArg (fun f : Module.End K N_M ↦ (f w.1 : M)) (ρS.map_add s₁ s₂)
      map_smul' := fun c s ↦ by
        ext w; exact congrArg (fun f : Module.End K N_M ↦ (f w.1 : M)) (ρS.map_smul c s)
      map_lie' := fun {s₁ s₂} ↦ by
        ext w
        have h := congrArg (fun f : Module.End K N_M ↦ (f w.1 : M)) (ρS.map_lie (x := s₁) (y := s₂))
        change ((ρS ⁅s₁, s₂⁆) w.1 : M) = (⁅(ρS s₁).restrict (hW_S χ s₁),
          (ρS s₂).restrict (hW_S χ s₂)⁆ w : M)
        rw [LieRing.of_associative_ring_bracket] at h ⊢
        exact h }
  have hcompl_χ : ∀ χ : ι, ∃ V_χ : Submodule K (W χ),
      IsCompl ((D_NM ⊓ W χ).comap (W χ).subtype) V_χ ∧
        (∀ s : S_M, ∀ v ∈ V_χ, ρS_W χ s v ∈ V_χ) := by
    intro χ
    let _ : LieRingModule S_M (W χ) := LieRingModule.compLieHom (W χ) (ρS_W χ)
    let _ : LieModule K S_M (W χ) := lieModuleOfEnd (ρS_W χ)
    let D_χ : LieSubmodule K S_M (W χ) :=
      { (D_NM ⊓ W χ).comap (W χ).subtype with
        lie_mem := fun {s w} hw ↦ ⟨hD_inv S_M s w.1 hw.1, hW_S χ s w.1 hw.2⟩ }
    obtain ⟨V_χ, hV_χ⟩ := TauCeti.exists_isCompl_of_isKilling D_χ
    have hV_χ' : IsCompl D_χ.toSubmodule V_χ.toSubmodule :=
      ⟨disjoint_iff.mpr (eq_bot_iff.mpr fun a ha ↦ hV_χ.disjoint.le_bot ha),
       codisjoint_iff.mpr (eq_top_iff.mpr fun a _ ↦ by
         have ha' : a ∈ D_χ ⊔ V_χ := hV_χ.codisjoint.eq_top ▸ LieSubmodule.mem_top a
         exact ha')⟩
    exact ⟨V_χ.toSubmodule, hV_χ', fun s v hv ↦ V_χ.lie_mem hv⟩
  choose V_χ hV_compl hV_S using hcompl_χ
  let V : Submodule K N_M := ⨆ χ : ι, (V_χ χ).map (W χ).subtype
  refine ⟨V, ⟨?_, ?_⟩, ?_, ?_⟩
  · refine disjoint_iff.mpr (le_bot_iff.mp fun x ⟨hxD, hxV⟩ ↦ ?_); rw [Submodule.mem_bot]
    obtain ⟨fD, hfD_mem, hfD_sum⟩ :=
      (Submodule.mem_iSup_iff_exists_finsupp (fun χ : ι ↦ D_NM ⊓ W χ) x).mp (hD_eq ▸ hxD)
    obtain ⟨fV, hfV_mem, hfV_sum⟩ :=
      (Submodule.mem_iSup_iff_exists_finsupp (fun χ : ι ↦ (V_χ χ).map (W χ).subtype) x).mp hxV
    let liftW (f : ι →₀ N_M) : ⨁ χ : ι, W χ := f.sum fun χ y ↦
      if hy : y ∈ W χ then DirectSum.of (fun i : ι ↦ W i) χ ⟨y, hy⟩ else 0
    have hcoe_lift : ∀ (f : ι →₀ N_M), (∀ χ, f χ ∈ W χ) →
        DirectSum.coeLinearMap W (liftW f) = f.sum fun _ y ↦ y := fun f hf ↦ by
      simp only [liftW, Finsupp.sum, map_sum]
      refine Finset.sum_congr rfl fun χ _ ↦ ?_
      split_ifs with h
      · exact DirectSum.coeLinearMap_of W χ ⟨f χ, h⟩
      · exact absurd (hf χ) h
    have hcoe_sum : DirectSum.coeLinearMap W (liftW fD) = DirectSum.coeLinearMap W (liftW fV) := by
      have hfV_W : ∀ χ, fV χ ∈ W χ := fun χ ↦ by
        obtain ⟨w, _, hw_eq⟩ := Submodule.mem_map.mp (hfV_mem χ); rw [← hw_eq]; exact w.2
      exact (hcoe_lift fD (fun χ ↦ (hfD_mem χ).2)).trans (hfD_sum.trans hfV_sum.symm) |>.trans
        (hcoe_lift fV hfV_W).symm
    have hg_eq : liftW fD = liftW fV :=
      (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hW_indep hW_top).injective
        hcoe_sum
    have hcoeff_eq : ∀ χ : ι, fD χ = fV χ := fun χ ↦ by
      have hχ := congrArg (fun z : ⨁ i : ι, W i ↦ (z χ : N_M)) hg_eq
      have eval_sum : ∀ (f : ι →₀ N_M), (∀ i, f i ∈ W i) →
          ((liftW f) χ : N_M) = f χ := fun f hf ↦ by
        dsimp only [liftW]; rw [Finsupp.sum, DFinsupp.finsetSum_apply]
        by_cases hmem : χ ∈ f.support
        · rw [Finset.sum_eq_single χ (fun b _ hb ↦ by
              split_ifs with hbW
              · exact DirectSum.of_eq_of_ne (β := fun i : ι ↦ W i) b χ ⟨f b, hbW⟩ hb.symm
              · exact absurd (hf b) hbW)
            (fun h ↦ False.elim (h hmem))]
          split_ifs with hχW
          · rw [DirectSum.of_eq_same]
          · exact absurd (hf χ) hχW
        · rw [Finset.sum_eq_zero (fun b _ ↦ by
              by_cases hbχ : b = χ
              · subst hbχ; rw [Finsupp.notMem_support_iff.mp hmem]
                split_ifs with h0
                · rw [DirectSum.of_eq_same]; rfl
                · exact absurd (W b).zero_mem h0
              · split_ifs with hbW
                · exact DirectSum.of_eq_of_ne (β := fun i : ι ↦ W i) b χ ⟨f b, hbW⟩ (Ne.symm hbχ)
                · exact absurd (hf b) hbW)]
          exact (Finsupp.notMem_support_iff.mp hmem).symm
      rw [eval_sum fD (fun i ↦ (hfD_mem i).2),
        eval_sum fV (fun i ↦ by
          obtain ⟨w, _, hw_eq⟩ := Submodule.mem_map.mp (hfV_mem i); rw [← hw_eq]; exact w.2)]
        at hχ
      exact hχ
    rw [← hfV_sum, Finsupp.sum]
    refine Finset.sum_eq_zero fun χ _ ↦ ?_
    obtain ⟨w, hwV, hw_eq⟩ := Submodule.mem_map.mp (hfV_mem χ)
    have hwD : w ∈ (D_NM ⊓ W χ).comap (W χ).subtype :=
      ⟨by change (w : N_M) ∈ D_NM
          have hw_val : (w : N_M) = fV χ := hw_eq
          rw [hw_val, ← hcoeff_eq χ]; exact (hfD_mem χ).1, w.2⟩
    have hw0 : w = 0 := (Submodule.mem_bot _).mp ((hV_compl χ).disjoint.le_bot ⟨hwD, hwV⟩)
    rw [← hw_eq, hw0, map_zero]
  · rw [codisjoint_iff, eq_top_iff, ← hW_top]; refine iSup_le fun χ w hw ↦ ?_
    obtain ⟨d, hd, v, hv, hdv⟩ := Submodule.mem_sup.mp
      ((hV_compl χ).codisjoint.eq_top ▸ Submodule.mem_top :
        (⟨w, hw⟩ : W χ) ∈ ((D_NM ⊓ W χ).comap (W χ).subtype) ⊔ V_χ χ)
    have hval : w = (d : N_M) + (v : N_M) := (congrArg Subtype.val hdv).symm
    rw [hval]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hd.1)
      (Submodule.mem_sup_right (Submodule.mem_iSup_of_mem χ (Submodule.mem_map_of_mem hv)))
  · intro s hs v hv
    refine Submodule.iSup_induction (motive := fun x : N_M ↦ ρS ⟨s, hs⟩ x ∈ V)
      _ hv (fun χ x hx ↦ ?_) (by simp) (fun _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hx
    exact Submodule.mem_iSup_of_mem χ
      (Submodule.mem_map.mpr ⟨ρS_W χ ⟨s, hs⟩ w, hV_S χ ⟨s, hs⟩ w hw, rfl⟩)
  · intro t ht v hv
    refine Submodule.iSup_induction (motive := fun x : N_M ↦ ρT ⟨t, ht⟩ x ∈ V)
      _ hv (fun χ x hx ↦ ?_) (by simp) (fun _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hx
    have heig : ρT ⟨t, ht⟩ ((W χ).subtype w) = χ ⟨t, ht⟩ • ((W χ).subtype w) :=
      (LieModule.mem_weightSpace χ (w : N_M)).mp w.2 ⟨t, ht⟩
    rw [heig]; exact Submodule.mem_iSup_of_mem χ
      (Submodule.smul_mem _ (χ ⟨t, ht⟩) (Submodule.mem_map_of_mem hw))

private theorem malcevSplitting_nilradical_ident {K M : Type*} [Field K] [CharZero K]
    [LieRing M] [LieAlgebra K M] [FiniteDimensional K M] (I_L : LieIdeal K M) :
    I_L ⊓ TauCeti.LieAlgebra.nilradical K M =
      (TauCeti.LieAlgebra.nilradical K I_L).map I_L.incl := by
  let N_M : LieIdeal K M := I_L ⊓ TauCeti.LieAlgebra.nilradical K M
  refine le_antisymm ?_ ?_
  · have _ : LieRing.IsNilpotent N_M := LieIdeal.isNilpotent_of_le inf_le_right inferInstance
    have hN_comap_nil : LieRing.IsNilpotent (N_M.comap I_L.incl) :=
      (I_L.incl.lieIdealComap_injective N_M Subtype.val_injective).lieAlgebra_isNilpotent
    intro x hx
    exact LieIdeal.mem_map (f := I_L.incl)
      (LieIdeal.le_nilradical K I_L (N_M.comap I_L.incl) hN_comap_nil
        (show (⟨x, hx.1⟩ : I_L) ∈ N_M.comap I_L.incl from ⟨hx.1, hx.2⟩))
  · let J_N : LieIdeal K M :=
      { toSubmodule := (TauCeti.LieAlgebra.nilradical K I_L).toSubmodule.map I_L.incl.toLinearMap
        lie_mem := fun {z y} hy ↦ by
          obtain ⟨n, hn, rfl⟩ := Submodule.mem_map.mp hy
          let adZ : LieDerivation K I_L I_L :=
            { toFun := fun w ↦ ⟨⁅z, (w : M)⁆, I_L.lie_mem w.2⟩
              map_add' := fun _ _ ↦ Subtype.ext (lie_add _ _ _)
              map_smul' := fun _ _ ↦ Subtype.ext (lie_smul _ _ _)
              leibniz' := fun a b ↦ Subtype.ext (by
                change ⁅z, ⁅(a : M), (b : M)⁆⁆ = ⁅(a : M), ⁅z, (b : M)⁆⁆ - ⁅(b : M), ⁅z, (a : M)⁆⁆
                rw [leibniz_lie, add_comm, sub_eq_add_neg]; congr 1
                exact (lie_skew ⁅z, (a : M)⁆ (b : M)).symm) }
          exact Submodule.mem_map_of_mem (derivation_mem_nilradical_of_mem adZ hn) }
    have hJN_nil : LieRing.IsNilpotent J_N := by
      let eJ : TauCeti.LieAlgebra.nilradical K I_L ≃ₗ⁅K⁆ J_N :=
        { toFun := fun n ↦ ⟨(n.1 : M), ⟨n.1, n.2, rfl⟩⟩
          invFun := fun y ↦
            ⟨(Submodule.mem_map.mp y.2).choose, (Submodule.mem_map.mp y.2).choose_spec.1⟩
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl, map_lie' := fun {_ _} ↦ rfl
          left_inv := fun n ↦ Subtype.ext (Subtype.ext
            ((Submodule.mem_map.mp (⟨n.1, n.2, rfl⟩ : (n.1 : M) ∈ J_N)).choose_spec.2))
          right_inv := fun y ↦ Subtype.ext ((Submodule.mem_map.mp y.2).choose_spec.2) }
      exact eJ.symm.injective.lieAlgebra_isNilpotent
    rw [LieIdeal.map_of_image (by ext y; rfl : (I_L.incl '' _) = (J_N : Set M))]
    intro y hy; obtain ⟨n, _, rfl⟩ := Submodule.mem_map.mp hy
    exact ⟨n.2, LieIdeal.le_nilradical K M J_N hJN_nil hy⟩

private theorem malcevSplitting_quotient_equiv_reductive {K L M : Type*} [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L]
    [LieRing M] [LieAlgebra K M] [FiniteDimensional K M]
    (α : L →ₗ⁅K⁆ M) (hinj : Function.Injective α)
    (I_L : LieIdeal K M) (hI_L : I_L.toLieSubalgebra = α.range)
    (hsup_IU : α.range.toSubmodule ⊔ (TauCeti.LieAlgebra.nilradical K M).toSubmodule = ⊤)
    (S_M T_M : LieSubalgebra K M) [LieAlgebra.IsSemisimple K S_M] [IsLieAbelian T_M]
    (hsup_STU : S_M.toSubmodule ⊔ T_M.toSubmodule ⊔
      (TauCeti.LieAlgebra.nilradical K M).toSubmodule = ⊤)
    (hcomm_TS : ∀ t ∈ T_M, ∀ s ∈ S_M, ⁅t, s⁆ = 0)
    (had_TM : ∀ t ∈ T_M, (LieAlgebra.ad K M t).IsSemisimple ∧ (t ≠ 0 → LieAlgebra.ad K M t ≠ 0)) :
    Nonempty ((L ⧸ TauCeti.LieAlgebra.nilradical K L) ≃ₗ⁅K⁆ lieSubalgebraSup S_M T_M hcomm_TS) := by
  classical
  let P_M := lieSubalgebraSup S_M T_M hcomm_TS
  let U_M := TauCeti.LieAlgebra.nilradical K M
  let N_L := TauCeti.LieAlgebra.nilradical K L
  let N_M : LieIdeal K M := I_L ⊓ U_M
  let eL_I : L ≃ₗ⁅K⁆ I_L := (LieEquiv.ofInjective α hinj).trans
    (LieEquiv.ofEq α.range I_L.toLieSubalgebra (congrArg SetLike.coe hI_L.symm))
  have hCompl_UP : IsCompl U_M.toSubmodule P_M.toSubmodule := by
    refine ⟨disjoint_iff.mpr (le_bot_iff.mp fun x ⟨hxU, hxP⟩ ↦ ?_),
      codisjoint_iff.mpr (eq_top_iff.mpr fun x _ ↦ ?_)⟩
    · rw [Submodule.mem_bot]
      obtain ⟨s, hs, t, ht, rfl⟩ := Submodule.mem_sup.mp hxP
      have hSU_bot : S_M.toSubmodule ⊓ U_M.toSubmodule = ⊥ := by
        refine eq_bot_iff.mpr fun y ⟨hyS, hyU⟩ ↦ ?_; rw [Submodule.mem_bot]
        let J_S : LieIdeal K S_M := U_M.comap S_M.incl
        have _ : LieRing.IsNilpotent J_S :=
          (S_M.incl.lieIdealComap_injective U_M Subtype.val_injective).lieAlgebra_isNilpotent
        have hJS_bot : J_S = ⊥ := LieAlgebra.HasTrivialRadical.eq_bot_of_isSolvable J_S
        have hy_JS : (⟨y, hyS⟩ : S_M) ∈ J_S := hyU
        rw [hJS_bot, LieSubmodule.mem_bot] at hy_JS; exact congrArg Subtype.val hy_JS
      have hTU_disj : Disjoint T_M.toSubmodule U_M.toSubmodule :=
        disjoint_toric_nilradical_of_isSplit had_TM
      let S_Q : LieSubalgebra K (M ⧸ U_M) := S_M.map U_M.mkQ
      let T_Q : LieSubalgebra K (M ⧸ U_M) := T_M.map U_M.mkQ
      have _ : LieAlgebra.IsSemisimple K S_Q := isSemisimple_of_lieEquiv_toric
        ((LieEquiv.ofInjective (U_M.mkQ.comp S_M.incl) (by
          rw [← LieHom.ker_eq_bot, eq_bot_iff]; rintro ⟨y, hyS⟩ hy; rw [LieSubmodule.mem_bot]
          have hyU : y ∈ U_M := (LieIdeal.mkQ_eq_zero U_M).mp hy
          exact Subtype.ext ((Submodule.mem_bot _).mp
            (hSU_bot ▸ (show y ∈ S_M.toSubmodule ⊓ U_M.toSubmodule from ⟨hyS, hyU⟩))))).trans
          (LieEquiv.ofEq (U_M.mkQ.comp S_M.incl).range S_Q
            (by ext q; simp [S_Q, LieSubalgebra.mem_map])))
      have hTQ_ab : IsLieAbelian T_Q := (lie_abelian_iff_equiv_lie_abelian
        ((LieEquiv.ofInjective (U_M.mkQ.comp T_M.incl) (by
          rw [← LieHom.ker_eq_bot, eq_bot_iff]; rintro ⟨y, hyT⟩ hy; rw [LieSubmodule.mem_bot]
          exact Subtype.ext ((Submodule.mem_bot _).mp
            (hTU_disj.le_bot ⟨hyT, (LieIdeal.mkQ_eq_zero U_M).mp hy⟩)))).trans
          (LieEquiv.ofEq (U_M.mkQ.comp T_M.incl).range T_Q (by
            ext q; simp [T_Q, LieSubalgebra.mem_map])))).mp ‹IsLieAbelian T_M›
      have _ : LieAlgebra.IsSolvable T_Q := LieAlgebra.ofAbelianIsSolvable T_Q
      let J_ST : LieIdeal K S_Q :=
        { carrier := { q : S_Q | (q : M ⧸ U_M) ∈ T_Q }, zero_mem' := T_Q.zero_mem
          add_mem' := fun ha hb ↦ T_Q.add_mem ha hb, smul_mem' := fun c {_} ha ↦ T_Q.smul_mem c ha
          lie_mem := fun {q₁ q₂} hq₂ ↦ by
            obtain ⟨a, ha, ha_eq⟩ := (LieSubalgebra.mem_map U_M.mkQ T_M (q₂ : M ⧸ U_M)).mp hq₂
            obtain ⟨b, hb, hb_eq⟩ := (LieSubalgebra.mem_map U_M.mkQ S_M (q₁ : M ⧸ U_M)).mp q₁.2
            change ⁅(q₁ : M ⧸ U_M), (q₂ : M ⧸ U_M)⁆ ∈ T_Q
            rw [← ha_eq, ← hb_eq, ← U_M.mkQ.map_lie, ← lie_skew b a,
              hcomm_TS a ha b hb, neg_zero, map_zero]; exact T_Q.zero_mem }
      have _ : LieAlgebra.IsSolvable J_ST := by
        let f : J_ST →ₗ⁅K⁆ T_Q :=
          { toFun := fun q ↦ ⟨(q.1 : M ⧸ U_M), q.2⟩
            map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl, map_lie' := fun {_ _} ↦ rfl }
        have hfinj : Function.Injective f := fun a b h ↦
          Subtype.ext (Subtype.ext (congrArg (Subtype.val : T_Q → M ⧸ U_M) h))
        exact hfinj.lieAlgebra_isSolvable
      have hJST_bot : J_ST = ⊥ := LieAlgebra.HasTrivialRadical.eq_bot_of_isSolvable J_ST
      have hsQ_eq : U_M.mkQ s = U_M.mkQ (-t) := by
        have h0 : U_M.mkQ (s + t) = 0 := (LieIdeal.mkQ_eq_zero U_M).mpr hxU
        rw [map_add, add_eq_zero_iff_eq_neg, ← map_neg] at h0; exact h0
      have hsQ_mem : (⟨U_M.mkQ s,
          (LieSubalgebra.mem_map U_M.mkQ S_M _).mpr ⟨s, hs, rfl⟩⟩ : S_Q) ∈ J_ST := by
        change U_M.mkQ s ∈ T_Q; rw [hsQ_eq]
        exact (LieSubalgebra.mem_map U_M.mkQ T_M _).mpr ⟨-t, T_M.neg_mem ht, rfl⟩
      rw [hJST_bot, LieSubmodule.mem_bot] at hsQ_mem
      have hsU : s ∈ U_M := (LieIdeal.mkQ_eq_zero U_M).mp (congrArg Subtype.val hsQ_mem)
      have hs0 : s = 0 := (Submodule.mem_bot _).mp
        (hSU_bot ▸ (show s ∈ S_M.toSubmodule ⊓ U_M.toSubmodule from ⟨hs, hsU⟩))
      subst hs0; rw [zero_add] at hxU
      have ht0 : t = 0 := (Submodule.mem_bot _).mp (hTU_disj.le_bot ⟨ht, hxU⟩)
      rw [ht0, add_zero]
    · have hx' : x ∈ P_M.toSubmodule ⊔ U_M.toSubmodule := hsup_STU ▸ Submodule.mem_top
      rwa [sup_comm] at hx'
  let φ : I_L →ₗ⁅K⁆ M ⧸ U_M := U_M.mkQ.comp I_L.incl
  have hφ_surj : Function.Surjective φ := by
    intro q; obtain ⟨m, rfl⟩ := U_M.surjective_mkQ q
    have hI_sub : I_L.toSubmodule = α.range.toSubmodule := congrArg LieSubalgebra.toSubmodule hI_L
    obtain ⟨i, hi, u, hu, rfl⟩ := Submodule.mem_sup.mp
      (by rw [hI_sub]; exact hsup_IU ▸ Submodule.mem_top : m ∈ I_L.toSubmodule ⊔ U_M.toSubmodule)
    exact ⟨⟨i, hi⟩, by
      change U_M.mkQ i = U_M.mkQ (i + u)
      rw [map_add, (LieIdeal.mkQ_eq_zero U_M).mpr hu, add_zero]⟩
  have hφ_ker : φ.ker = N_M.comap I_L.incl := by
    ext ⟨i, hi⟩
    simp only [φ, LieHom.mem_ker, LieHom.comp_apply, LieIdeal.mkQ_eq_zero, LieIdeal.mem_comap]
    exact ⟨fun hu ↦ ⟨hi, hu⟩, fun h ↦ h.2⟩
  let eQ₁ : (I_L ⧸ N_M.comap I_L.incl) ≃ₗ⁅K⁆ (M ⧸ U_M) := hφ_ker ▸ lieQuotEquivRange φ hφ_surj
  have hU_comap_nil : LieRing.IsNilpotent (U_M.comap I_L.incl) :=
    (I_L.incl.lieIdealComap_injective U_M Subtype.val_injective).lieAlgebra_isNilpotent
  have hNL_map : N_L.map eL_I.toLieHom = N_M.comap I_L.incl := by
    rw [TauCeti.LieAlgebra.nilradical_map_equiv K L eL_I]
    ext y; simp only [LieIdeal.mem_comap]
    refine ⟨fun hy ↦ ⟨y.2, ?_⟩,
      fun hy ↦ LieIdeal.le_nilradical K I_L (U_M.comap I_L.incl) hU_comap_nil hy.2⟩
    have hmap : (y : M) ∈ (TauCeti.LieAlgebra.nilradical K I_L).map I_L.incl :=
      LieIdeal.mem_map hy
    rw [← malcevSplitting_nilradical_ident I_L] at hmap; exact hmap.2
  let eQ₂ : (L ⧸ N_L) ≃ₗ⁅K⁆ (I_L ⧸ N_M.comap I_L.incl) :=
    lieQuotEquivOfEquiv N_L (N_M.comap I_L.incl) eL_I hNL_map
  exact ⟨eQ₂.trans (eQ₁.trans (U_M.quotientEquivOfIsCompl P_M hCompl_UP))⟩

private theorem semisimple_part_le_ideal_of_malcevSplitting {K L M : Type*} [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L]
    [LieRing M] [LieAlgebra K M] [FiniteDimensional K M]
    (α : L →ₗ⁅K⁆ M) (I_L : LieIdeal K M) (hI_L : I_L.toLieSubalgebra = α.range)
    (hsup_IU : α.range.toSubmodule ⊔ (TauCeti.LieAlgebra.nilradical K M).toSubmodule = ⊤)
    (S_M : LieSubalgebra K M) [LieAlgebra.IsSemisimple K S_M] : S_M ≤ I_L.toLieSubalgebra := by
  have hquot_sol : LieAlgebra.IsSolvable (M ⧸ I_L) := by
    let ψ : TauCeti.LieAlgebra.nilradical K M →ₗ⁅K⁆ M ⧸ I_L :=
      I_L.mkQ.comp (TauCeti.LieAlgebra.nilradical K M).incl
    have hψ_surj : Function.Surjective ψ := by
      intro q; obtain ⟨m, rfl⟩ := I_L.surjective_mkQ q
      have hI_sub : I_L.toSubmodule = α.range.toSubmodule := congrArg LieSubalgebra.toSubmodule hI_L
      obtain ⟨i, hi, u, hu, rfl⟩ := Submodule.mem_sup.mp (by
        rw [hI_sub]; exact hsup_IU ▸ Submodule.mem_top :
          m ∈ I_L.toSubmodule ⊔ (TauCeti.LieAlgebra.nilradical K M).toSubmodule)
      exact ⟨⟨u, hu⟩, by
        change I_L.mkQ u = I_L.mkQ (i + u)
        rw [map_add, (LieIdeal.mkQ_eq_zero I_L).mpr hi, zero_add]⟩
    let T_nil : LieIdeal K (TauCeti.LieAlgebra.nilradical K M) := ⊤
    have htop_sol : LieAlgebra.IsSolvable (T_nil.map ψ) := LieIdeal.isSolvable_map ψ T_nil hψ_surj
    have hmap_top : T_nil.map ψ = ⊤ := eq_top_iff.mpr fun q _ ↦ by
      obtain ⟨u, rfl⟩ := hψ_surj q; exact LieIdeal.mem_map (LieSubmodule.mem_top u)
    exact (LieAlgebra.solvable_iff_equiv_solvable
      ((LieEquiv.ofEq (T_nil.map ψ).toLieSubalgebra
        (⊤ : LieIdeal K (M ⧸ I_L)).toLieSubalgebra (by rw [hmap_top])).trans
        LieSubalgebra.topEquiv)).mp htop_sol
  have _ := hquot_sol
  let K_S : LieIdeal K S_M := I_L.comap S_M.incl
  have hKS_top : K_S = ⊤ := by
    refine le_antisymm le_top ?_
    rw [← LieAlgebra.IsSemisimple.sSup_atoms_eq_top (R := K) (L := S_M)]
    refine sSup_le fun J hJ ↦ ?_; by_contra hnot
    have hdisj : J ⊓ K_S = ⊥ :=
      (hJ.le_iff.mp inf_le_left).resolve_right fun heq ↦ hnot (heq ▸ inf_le_right)
    let fJ : J →ₗ⁅K⁆ M ⧸ I_L :=
      { toFun := fun x ↦ I_L.mkQ x.1.1
        map_add' := fun _ _ ↦ map_add _ _ _, map_smul' := fun _ _ ↦ map_smul _ _ _
        map_lie' := fun {_ _} ↦ LieHom.map_lie _ _ _ }
    have hfinj : Function.Injective fJ := by
      rw [← LieHom.ker_eq_bot, eq_bot_iff]; rintro ⟨x, hxJ⟩ hx; rw [LieSubmodule.mem_bot]
      have hxKS : x ∈ K_S := (LieIdeal.mkQ_eq_zero I_L).mp hx
      have hx0 : x = 0 := (LieSubmodule.mem_bot _).mp
        (hdisj ▸ (show x ∈ J ⊓ K_S from ⟨hxJ, hxKS⟩))
      exact Subtype.ext hx0
    have _ : LieAlgebra.IsSolvable J := hfinj.lieAlgebra_isSolvable
    have _ : Nontrivial J := by
      obtain ⟨x, hxJ, hx0⟩ := (Submodule.ne_bot_iff J.toSubmodule).mp fun h ↦ hJ.1
        (LieSubmodule.ext _ _ fun y ↦ ⟨fun hy ↦ (SetLike.ext_iff.mp h y).mp hy,
          fun hy ↦ (SetLike.ext_iff.mp h y).mpr hy⟩)
      exact ⟨⟨⟨x, hxJ⟩, 0, fun h ↦ hx0 (congrArg Subtype.val h)⟩⟩
    have hlt : LieAlgebra.derivedSeries K J 1 < ⊤ :=
      LieAlgebra.derivedSeries_lt_top_of_solvable K J
    obtain ⟨J_c, hJ_c⟩ := TauCeti.exists_isCompl_of_isKilling J
    let J' : LieIdeal K S_M :=
      { toSubmodule := (LieAlgebra.derivedSeries K J 1).toSubmodule.map J.incl.toLinearMap
        lie_mem := fun {s y} hy ↦ by
          obtain ⟨d, _, rfl⟩ := Submodule.mem_map.mp hy
          obtain ⟨j, hj, k, hk, rfl⟩ := Submodule.mem_sup.mp
            (hJ_c.codisjoint.eq_top ▸ Submodule.mem_top : s ∈ J ⊔ J_c)
          have hkd0 : ⁅k, (d : S_M)⁆ = 0 := by
            have hk_neg : ⁅k, (d : S_M)⁆ ∈ J_c := by
              rw [← lie_skew k (d : S_M)]; exact J_c.neg_mem (J_c.lie_mem hk)
            exact (LieSubmodule.mem_bot _).mp (hJ_c.disjoint.le_bot ⟨J.lie_mem d.2, hk_neg⟩)
          change ⁅j + k, (d : S_M)⁆ ∈ _; rw [add_lie, hkd0, add_zero]
          exact Submodule.mem_map.mpr ⟨⁅(⟨j, hj⟩ : J), d⁆,
            LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top d), rfl⟩ }
    have hJ'_le : J' ≤ J := fun y hy ↦ by
      obtain ⟨d, _, rfl⟩ := Submodule.mem_map.mp hy; exact d.2
    have hJ'_ne : J' ≠ J := fun heq ↦ hlt.ne (eq_top_iff.mpr fun x _ ↦ by
      have hxJ' : (x : S_M) ∈ J' := by rw [heq]; exact x.2
      obtain ⟨d, hd, hdx⟩ := Submodule.mem_map.mp hxJ'
      exact (show d = x from Subtype.ext hdx) ▸ hd)
    have hJ'_bot : J' = ⊥ := hJ.lt_iff.mp (lt_of_le_of_ne hJ'_le hJ'_ne)
    refine LieAlgebra.IsSemisimple.non_abelian_of_isAtom J hJ ⟨fun a b ↦ ?_⟩
    have hab : ⁅a, b⁆ ∈ LieAlgebra.derivedSeries K J 1 :=
      LieSubmodule.lie_mem_lie (LieSubmodule.mem_top a) (LieSubmodule.mem_top b)
    have hab' : (⁅a, b⁆ : S_M) ∈ J' := Submodule.mem_map.mpr ⟨⁅a, b⁆, hab, rfl⟩
    rw [hJ'_bot, LieSubmodule.mem_bot] at hab'; exact Subtype.ext hab'
  intro x hxS
  have hxKS : (⟨x, hxS⟩ : S_M) ∈ K_S := hKS_top ▸ LieSubmodule.mem_top _; exact hxKS

private theorem isCompl_radical_semisimple_of_malcevSplitting {K M : Type*} [Field K]
    [LieRing M] [LieAlgebra K M] [FiniteDimensional K M]
    (I_L : LieIdeal K M) (S_M T_M : LieSubalgebra K M)
    [LieAlgebra.IsSemisimple K S_M] [IsLieAbelian T_M]
    (hSM_le_IL : S_M ≤ I_L.toLieSubalgebra)
    (hsup_STU : S_M.toSubmodule ⊔ T_M.toSubmodule ⊔
      (TauCeti.LieAlgebra.nilradical K M).toSubmodule = ⊤)
    (hcomm_TS : ∀ t ∈ T_M, ∀ s ∈ S_M, ⁅t, s⁆ = 0) :
    IsCompl (LieAlgebra.radical K I_L).toSubmodule (S_M.comap I_L.incl).toSubmodule := by
  let U_M := TauCeti.LieAlgebra.nilradical K M
  have _ : LieRing.IsNilpotent U_M := TauCeti.LieAlgebra.nilradicalIsNilpotent K M
  let S_I : LieSubalgebra K I_L := S_M.comap I_L.incl
  have heSI : S_I ≃ₗ⁅K⁆ S_M :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩, invFun := fun x ↦ ⟨⟨x.1, hSM_le_IL x.2⟩, x.2⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl, map_lie' := fun {_ _} ↦ rfl
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl), right_inv := fun _ ↦ Subtype.ext rfl }
  have _ : LieAlgebra.IsSemisimple K S_I := isSemisimple_of_lieEquiv_toric heSI.symm
  refine ⟨disjoint_iff.mpr (le_bot_iff.mp fun x ⟨hxR, hxS⟩ ↦ ?_),
    codisjoint_iff.mpr (eq_top_iff.mpr fun x _ ↦ ?_)⟩
  · rw [Submodule.mem_bot]
    let J_SI : LieIdeal K S_I := (LieAlgebra.radical K I_L).comap S_I.incl
    have _ : LieAlgebra.IsSolvable J_SI := by
      let f : J_SI →ₗ⁅K⁆ LieAlgebra.radical K I_L :=
        { toFun := fun y ↦ ⟨(y.1 : I_L), y.2⟩
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl, map_lie' := fun {_ _} ↦ rfl }
      exact Function.Injective.lieAlgebra_isSolvable (f := f) fun a b h ↦
        Subtype.ext (Subtype.ext (congrArg (Subtype.val : LieAlgebra.radical K I_L → I_L) h))
    have hJSI_bot : J_SI = ⊥ := LieAlgebra.HasTrivialRadical.eq_bot_of_isSolvable J_SI
    have hx_JSI : (⟨x, hxS⟩ : S_I) ∈ J_SI := hxR
    rw [hJSI_bot, LieSubmodule.mem_bot] at hx_JSI; exact congrArg Subtype.val hx_JSI
  · obtain ⟨st, hst, u, hu, hxu⟩ := Submodule.mem_sup.mp
      (hsup_STU ▸ Submodule.mem_top : (x : M) ∈ S_M.toSubmodule ⊔ T_M.toSubmodule ⊔ U_M.toSubmodule)
    obtain ⟨s₀, hs₀, t₀, ht₀, rfl⟩ := Submodule.mem_sup.mp hst
    let TU : LieSubalgebra K M :=
      { toSubmodule := T_M.toSubmodule ⊔ U_M.toSubmodule
        lie_mem' := fun {a b} ha hb ↦ by
          obtain ⟨t₁, ht₁, u₁, hu₁, rfl⟩ := Submodule.mem_sup.mp ha
          obtain ⟨t₂, ht₂, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp hb
          have hbr : ⁅t₁ + u₁, t₂ + u₂⁆ = ⁅t₁, t₂⁆ + (⁅t₁, u₂⁆ - ⁅t₂, u₁⁆ + ⁅u₁, u₂⁆) := by
            rw [add_lie, lie_add, lie_add, ← lie_skew u₁ t₂]; abel
          rw [hbr]; exact Submodule.add_mem _ (Submodule.mem_sup_left (T_M.lie_mem ht₁ ht₂))
            (Submodule.mem_sup_right
              (U_M.add_mem (U_M.sub_mem (U_M.lie_mem hu₂) (U_M.lie_mem hu₁)) (U_M.lie_mem hu₂))) }
    have hTU_sol : LieAlgebra.IsSolvable TU := by
      let U_TU : LieIdeal K TU := U_M.comap TU.incl
      have hUTU_sol : LieAlgebra.IsSolvable U_TU := by
        let f : U_TU →ₗ⁅K⁆ U_M :=
          { toFun := fun y ↦ ⟨(y.1 : M), y.2⟩
            map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl, map_lie' := fun {_ _} ↦ rfl }
        exact Function.Injective.lieAlgebra_isSolvable (f := f) fun a b h ↦
          Subtype.ext (Subtype.ext (congrArg (Subtype.val : U_M → M) h))
      have hquot_ab : IsLieAbelian (TU ⧸ U_TU) := by
        refine ⟨fun q₁ q₂ ↦ ?_⟩
        induction q₁ using Submodule.Quotient.induction_on with | H a =>
        induction q₂ using Submodule.Quotient.induction_on with | H b =>
        rw [← LieIdeal.mkQ_apply, ← LieIdeal.mkQ_apply, ← LieHom.map_lie, LieIdeal.mkQ_eq_zero]
        obtain ⟨t₁, ht₁, u₁, hu₁, ha_eq⟩ := Submodule.mem_sup.mp a.2
        obtain ⟨t₂, ht₂, u₂, hu₂, hb_eq⟩ := Submodule.mem_sup.mp b.2
        have ht12 : ⁅t₁, t₂⁆ = 0 :=
          congrArg Subtype.val (‹IsLieAbelian T_M›.trivial ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩)
        change ⁅(a : M), (b : M)⁆ ∈ U_M
        rw [← ha_eq, ← hb_eq, add_lie, lie_add, lie_add, ht12, zero_add, ← lie_skew u₁ t₂]
        exact U_M.add_mem (U_M.lie_mem hu₂)
          (U_M.add_mem (U_M.neg_mem (U_M.lie_mem hu₁)) (U_M.lie_mem hu₂))
      have _ : LieAlgebra.IsSolvable (TU ⧸ U_TU) := LieAlgebra.ofAbelianIsSolvable (TU ⧸ U_TU)
      exact LieAlgebra.isSolvable_of_isSolvable_ideal_quotient U_TU hUTU_sol inferInstance
    have htu_mem_IL : t₀ + u ∈ I_L := by
      have hsub : t₀ + u = (x : M) - s₀ := by rw [← hxu]; abel
      rw [hsub]; exact I_L.sub_mem x.2 (hSM_le_IL hs₀)
    let J_TU : LieIdeal K I_L :=
      { carrier := { y : I_L | (y : M) ∈ TU }, zero_mem' := TU.zero_mem
        add_mem' := fun ha hb ↦ TU.add_mem ha hb, smul_mem' := fun c {_} ha ↦ TU.smul_mem c ha
        lie_mem := fun {z y} hy ↦ by
          obtain ⟨stz, hstz, uz, huz, hz_eq⟩ := Submodule.mem_sup.mp
            (hsup_STU ▸ Submodule.mem_top :
              (z : M) ∈ S_M.toSubmodule ⊔ T_M.toSubmodule ⊔ U_M.toSubmodule)
          obtain ⟨sz, hsz, tz, htz, hstz_eq⟩ := Submodule.mem_sup.mp hstz
          obtain ⟨ty, hty, uy, huy, hy_eq⟩ := Submodule.mem_sup.mp hy
          change ⁅(z : M), (y : M)⁆ ∈ TU
          rw [← hz_eq, ← hstz_eq, ← hy_eq, add_lie, add_lie, lie_add, lie_add, lie_add,
            ← lie_skew sz ty, hcomm_TS ty hty sz hsz, neg_zero, zero_add, ← lie_skew uz ty]
          exact Submodule.add_mem _
            (Submodule.add_mem _ (Submodule.mem_sup_right (U_M.lie_mem huy))
              (Submodule.add_mem _ (Submodule.mem_sup_left (T_M.lie_mem htz hty))
                (Submodule.mem_sup_right (U_M.lie_mem huy))))
            (Submodule.mem_sup_right
              (U_M.add_mem (U_M.neg_mem (U_M.lie_mem huz)) (U_M.lie_mem huy))) }
    have hJTU_sol : LieAlgebra.IsSolvable J_TU := by
      let f : J_TU →ₗ⁅K⁆ TU :=
        { toFun := fun y ↦ ⟨(y.1 : M), y.2⟩
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl, map_lie' := fun {_ _} ↦ rfl }
      exact Function.Injective.lieAlgebra_isSolvable (f := f) fun a b h ↦
        Subtype.ext (Subtype.ext (congrArg (Subtype.val : TU → M) h))
    have htu_rad : (⟨t₀ + u, htu_mem_IL⟩ : I_L) ∈ LieAlgebra.radical K I_L :=
      (le_sSup hJTU_sol : J_TU ≤ LieAlgebra.radical K I_L)
        (Submodule.add_mem _ (Submodule.mem_sup_left ht₀) (Submodule.mem_sup_right hu))
    have hx_eq : x = ⟨s₀, hSM_le_IL hs₀⟩ + ⟨t₀ + u, htu_mem_IL⟩ :=
      Subtype.ext (by change (x : M) = s₀ + (t₀ + u); rw [← hxu]; abel)
    rw [hx_eq, add_comm]
    exact Submodule.add_mem _ (Submodule.mem_sup_left htu_rad) (Submodule.mem_sup_right hs₀)

/-- Over an algebraically closed field `K` of characteristic zero, for every finite-dimensional
exact Lie algebra `L` with nilradical `N := TauCeti.LieAlgebra.nilradical K L`, the toric rank of
`L ⧸ N` does not exceed `dim (N ⧸ [N, N])`. -/
theorem toricRank_quotient_nilradical_le {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] (hExact : IsExactLieAlgebra K L) :
    toricRank K (L ⧸ TauCeti.LieAlgebra.nilradical K L) ≤
      Module.finrank K
        (TauCeti.LieAlgebra.nilradical K L ⧸
          LieAlgebra.derivedSeries K (TauCeti.LieAlgebra.nilradical K L) 1) := by
  classical
  obtain ⟨M, _, _, α, hα⟩ := exists_isMalcevSplitting K L
  rcases hα with ⟨hinj, hMsplit, ⟨I_L, hI_L⟩, hsup_IU, T_ext, hT_ext_ab, _, hcompl_IT⟩
  rcases hMsplit with ⟨hfinM, S_M, T_M, hS_M, hT_M, hsup_STU, hcomm_TS, had_TM⟩
  have _ : FiniteDimensional K M := hfinM
  have _ : LieAlgebra.IsSemisimple K S_M := hS_M
  have _ : IsLieAbelian T_M := hT_M
  let U_M := TauCeti.LieAlgebra.nilradical K M
  let N_L := TauCeti.LieAlgebra.nilradical K L
  let eL_I : L ≃ₗ⁅K⁆ I_L := (LieEquiv.ofInjective α hinj).trans
    (LieEquiv.ofEq α.range I_L.toLieSubalgebra (congrArg SetLike.coe hI_L.symm))
  have hExact_I : IsExactLieAlgebra K I_L := (isExactLieAlgebra_congr eL_I).mp hExact
  let N_M : LieIdeal K M := I_L ⊓ U_M
  have hNM_eq_nilI : N_M = (TauCeti.LieAlgebra.nilradical K I_L).map I_L.incl :=
    malcevSplitting_nilradical_ident I_L
  have hU_comap_nil : LieRing.IsNilpotent (U_M.comap I_L.incl) :=
    (I_L.incl.lieIdealComap_injective U_M Subtype.val_injective).lieAlgebra_isNilpotent
  let eNM_nilI : N_M ≃ₗ⁅K⁆ TauCeti.LieAlgebra.nilradical K I_L :=
    { toFun := fun x ↦ ⟨⟨x.1, x.2.1⟩,
        LieIdeal.le_nilradical K I_L (U_M.comap I_L.incl) hU_comap_nil x.2.2⟩
      invFun := fun n ↦ ⟨(n.1 : M), hNM_eq_nilI ▸ LieIdeal.mem_map n.2⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl, map_lie' := fun {_ _} ↦ rfl
      left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }
  let eNM_NL : N_M ≃ₗ⁅K⁆ N_L := eNM_nilI.trans (nilradicalEquivOfEquiv eL_I.symm)
  have hfin_ab : Module.finrank K (N_M ⧸ LieAlgebra.derivedSeries K N_M 1) =
      Module.finrank K (N_L ⧸ LieAlgebra.derivedSeries K N_L 1) :=
    (lieQuotEquivOfEquiv (LieAlgebra.derivedSeries K N_M 1) (LieAlgebra.derivedSeries K N_L 1)
      eNM_NL (LieIdeal.derivedSeries_map_eq 1 eNM_NL.surjective)).toLinearEquiv.finrank_eq
  let P_M := lieSubalgebraSup S_M T_M hcomm_TS
  obtain ⟨eQuot⟩ := malcevSplitting_quotient_equiv_reductive
    α hinj I_L hI_L hsup_IU S_M T_M hsup_STU hcomm_TS had_TM
  have htoric_eq : toricRank K (L ⧸ N_L) = toricRank K P_M := toricRank_congr eQuot
  obtain ⟨V, hV_compl, hV_S, hV_T⟩ :=
    exists_invariant_compl_derivedSeries_one N_M S_M T_M hcomm_TS (fun t ht ↦ (had_TM t ht).1)
  have hV_P : ∀ p ∈ P_M, ∀ v ∈ V, (⟨⁅p, (v : M)⁆, N_M.lie_mem v.2⟩ : N_M) ∈ V := by
    intro p hp v hv; obtain ⟨s, hs, t, ht, rfl⟩ := Submodule.mem_sup.mp hp
    have heq : (⟨⁅s + t, (v : M)⁆, N_M.lie_mem v.2⟩ : N_M) =
        ⟨⁅s, (v : M)⁆, N_M.lie_mem v.2⟩ + ⟨⁅t, (v : M)⁆, N_M.lie_mem v.2⟩ :=
      Subtype.ext (add_lie s t (v : M))
    rw [heq]; exact V.add_mem (hV_S s hs v hv) (hV_T t ht v hv)
  have hfin_V : Module.finrank K V =
      Module.finrank K (N_L ⧸ LieAlgebra.derivedSeries K N_L 1) := by
    let D_NM : Submodule K N_M := (LieAlgebra.derivedSeries K N_M 1).toSubmodule
    rw [← hfin_ab, ← (D_NM.quotientEquivOfIsCompl V hV_compl).finrank_eq]; rfl
  let ρ : P_M →ₗ⁅K⁆ Module.End K V :=
    { toFun := fun p ↦
        { toFun := fun v ↦ ⟨⟨⁅(p : M), (v.1 : M)⁆, N_M.lie_mem v.1.2⟩, hV_P p.1 p.2 v.1 v.2⟩
          map_add' := fun v₁ v₂ ↦ Subtype.ext (Subtype.ext (lie_add (p : M) (v₁.1 : M) (v₂.1 : M)))
          map_smul' := fun c v ↦ Subtype.ext (Subtype.ext (lie_smul c (p : M) (v.1 : M))) }
      map_add' := fun p₁ p₂ ↦ by ext v; exact add_lie (p₁ : M) (p₂ : M) (v.1 : M)
      map_smul' := fun c p ↦ by ext v; exact smul_lie c (p : M) (v.1 : M)
      map_lie' := fun {p₁ p₂} ↦ by
        ext v; rw [LieRing.of_associative_ring_bracket]
        change ⁅⁅(p₁ : M), (p₂ : M)⁆, (v.1 : M)⁆ =
          ⁅(p₁ : M), ⁅(p₂ : M), (v.1 : M)⁆⁆ - ⁅(p₂ : M), ⁅(p₁ : M), (v.1 : M)⁆⁆
        rw [leibniz_lie]; abel }
  have hρ_inj : Function.Injective ρ := by
    rw [← LieHom.ker_eq_bot, eq_bot_iff]; intro p hp; rw [LieSubmodule.mem_bot]
    rw [LieHom.mem_ker] at hp
    obtain ⟨s, hs, t, ht, hp_eq⟩ := Submodule.mem_sup.mp p.2
    have hSM_le_IL : S_M ≤ I_L.toLieSubalgebra :=
      semisimple_part_le_ideal_of_malcevSplitting α I_L hI_L hsup_IU S_M
    let S_I : LieSubalgebra K I_L := S_M.comap I_L.incl
    have hSI_compl : IsCompl (LieAlgebra.radical K I_L).toSubmodule S_I.toSubmodule :=
      isCompl_radical_semisimple_of_malcevSplitting I_L S_M T_M hSM_le_IL hsup_STU hcomm_TS
    have hvanish_NM : ∀ (y : M), (∀ v ∈ V, ⁅y, (v : M)⁆ = 0) →
        ∀ n ∈ N_M, ⁅y, (n : M)⁆ = 0 := by
      intro y hyV
      let kerY : LieSubalgebra K N_M :=
        { carrier := { n : N_M | ⁅y, (n : M)⁆ = 0 }, zero_mem' := lie_zero y
          add_mem' := fun ha hb ↦ by
            simp only [Set.mem_ofPred_eq] at ha hb ⊢
            rw [Submodule.coe_add, lie_add, ha, hb, add_zero]
          smul_mem' := fun c n hn ↦ by
            simp only [Set.mem_ofPred_eq] at hn ⊢; rw [Submodule.coe_smul, lie_smul, hn, smul_zero]
          lie_mem' := fun {a b} ha hb ↦ by
            simp only [Set.mem_ofPred_eq] at ha hb ⊢
            change ⁅y, ⁅(a : M), (b : M)⁆⁆ = 0
            rw [leibniz_lie, ha, hb, zero_lie, lie_zero, add_zero] }
      have _ : LieRing.IsNilpotent N_M := LieIdeal.isNilpotent_of_le inf_le_right inferInstance
      have htop : kerY = ⊤ := le_antisymm le_top
        ((lieSpan_eq_top_of_sup_derivedSeries_eq_top hV_compl.symm.codisjoint.eq_top) ▸
          LieSubalgebra.lieSpan_le.mpr fun v hv ↦ hyV v hv)
      exact fun n hn ↦ by
        have hmem : (⟨n, hn⟩ : N_M) ∈ (⊤ : LieSubalgebra K N_M) := LieSubalgebra.mem_top _
        rwa [← htop] at hmem
    have hs0 : s = 0 := by
      have hbr_zero : ∀ s₁ ∈ S_M, ⁅s₁, s⁆ = 0 := fun s₁ hs₁ ↦ by
        have hbr_NM := hvanish_NM ⁅s₁, s⁆ fun v hv ↦ by
          have hpv : ⁅(p : M), (v : M)⁆ = 0 :=
            congrArg (fun w : V ↦ (w.1 : M)) (LinearMap.congr_fun hp ⟨v, hv⟩)
          have hpsv : ⁅(p : M), ⁅s₁, (v : M)⁆⁆ = 0 :=
            congrArg (fun w : V ↦ (w.1 : M))
              (LinearMap.congr_fun hp ⟨⟨⁅s₁, (v : M)⁆, N_M.lie_mem v.2⟩, hV_S s₁ hs₁ v hv⟩)
          have hbr_eq : ⁅s₁, s⁆ = ⁅s₁, (p : M)⁆ := by
            rw [← hp_eq, lie_add, ← lie_skew s₁ t, hcomm_TS t ht s₁ hs₁, neg_zero, add_zero]
          have hleib := leibniz_lie s₁ (p : M) (v : M)
          rw [hpv, lie_zero, hpsv, add_zero] at hleib; rw [hbr_eq]; exact hleib.symm
        have hbr_SI : (⟨⁅s₁, s⁆, hSM_le_IL (S_M.lie_mem hs₁ hs)⟩ : I_L) ∈ S_I := S_M.lie_mem hs₁ hs
        exact congrArg Subtype.val (hExact_I.2 S_I hSI_compl _ hbr_SI fun n hn ↦
          Subtype.ext (hbr_NM (n : M) (hNM_eq_nilI ▸ LieIdeal.mem_map hn)))
      have hsZ : (⟨s, hs⟩ : S_M) ∈ LieAlgebra.center K S_M :=
        (LieModule.mem_maxTrivSubmodule K S_M S_M ⟨s, hs⟩).2 fun s₁ ↦
          Subtype.ext (hbr_zero s₁.1 s₁.2)
      rw [LieAlgebra.center_eq_bot K S_M, LieSubmodule.mem_bot] at hsZ
      exact congrArg Subtype.val hsZ
    subst hs0; rw [zero_add] at hp_eq
    have ht0 : t = 0 := by
      have ht_NM : ∀ n ∈ N_M, ⁅t, (n : M)⁆ = 0 := hvanish_NM t fun v hv ↦ by
        have hpv : ⁅(p : M), (v : M)⁆ = 0 :=
          congrArg (fun w : V ↦ (w.1 : M)) (LinearMap.congr_fun hp ⟨v, hv⟩)
        rwa [← hp_eq] at hpv
      have hcomm_M_IL : ⁅(⊤ : LieIdeal K M), (⊤ : LieIdeal K M)⁆ ≤ I_L := by
        rw [LieSubmodule.lie_le_iff]; intro x _ y _
        have hI_sub : I_L.toSubmodule = α.range.toSubmodule :=
          congrArg LieSubalgebra.toSubmodule hI_L
        obtain ⟨i₁, hi₁, t₁, ht₁, rfl⟩ := Submodule.mem_sup.mp
          (by rw [hI_sub]; exact hcompl_IT.codisjoint.eq_top ▸ Submodule.mem_top :
            x ∈ I_L.toSubmodule ⊔ T_ext.toSubmodule)
        obtain ⟨i₂, hi₂, t₂, ht₂, rfl⟩ := Submodule.mem_sup.mp
          (by rw [hI_sub]; exact hcompl_IT.codisjoint.eq_top ▸ Submodule.mem_top :
            y ∈ I_L.toSubmodule ⊔ T_ext.toSubmodule)
        have ht12 : ⁅t₁, t₂⁆ = 0 := congrArg Subtype.val (hT_ext_ab.trivial ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩)
        rw [add_lie, lie_add, lie_add, ht12, add_zero, ← lie_skew i₁ t₂]
        exact I_L.add_mem (I_L.add_mem (I_L.lie_mem hi₂) (I_L.neg_mem (I_L.lie_mem hi₁)))
          (I_L.lie_mem hi₂)
      let fU : Module.End K U_M := (LieAlgebra.ad K M t).restrict (fun u hu ↦ U_M.lie_mem hu)
      have hfU_nil : IsNilpotent fU := ⟨2, LinearMap.ext fun u ↦ Subtype.ext (by
        rw [pow_two, mul_apply_eq_comp, LinearMap.zero_apply, ZeroMemClass.coe_zero]
        exact ht_NM ⁅t, (u : M)⁆ ⟨hcomm_M_IL
          (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top t) (LieSubmodule.mem_top (u : M))),
          U_M.lie_mem u.2⟩)⟩
      have hfU_zero : fU = 0 :=
        eq_zero_of_isSemisimple_of_isNilpotent ((had_TM t ht).1.restrict _) hfU_nil
      have had_t_zero : LieAlgebra.ad K M t = 0 := by
        ext x; rw [LieAlgebra.ad_apply, LinearMap.zero_apply]
        obtain ⟨st, hst, u, hu, rfl⟩ := Submodule.mem_sup.mp
          (hsup_STU ▸ Submodule.mem_top : x ∈ S_M.toSubmodule ⊔ T_M.toSubmodule ⊔ U_M.toSubmodule)
        obtain ⟨s', hs', t', ht', rfl⟩ := Submodule.mem_sup.mp hst
        have htu : ⁅t, u⁆ = 0 := congrArg Subtype.val (LinearMap.congr_fun hfU_zero ⟨u, hu⟩)
        have htt' : ⁅t, t'⁆ = 0 := congrArg Subtype.val (hT_M.trivial ⟨t, ht⟩ ⟨t', ht'⟩)
        rw [lie_add, lie_add, hcomm_TS t ht s' hs', zero_add, htt', zero_add, htu]
      by_contra hne; exact (had_TM t ht).2 hne had_t_zero
    apply Subtype.ext; rw [← hp_eq, ht0]; rfl
  obtain ⟨T', hT'_toric, hT'_rank⟩ := exists_isToricSubalgebra_finrank_eq_toricRank K P_M
  have _ : IsLieAbelian T' := hT'_toric.1
  let ρT' : T' →ₗ⁅K⁆ Module.End K V := ρ.comp T'.incl
  have hρT'_ss : ∀ x : T', (ρT' x).IsSemisimple := by
    intro x; obtain ⟨s, hs, t, ht, hx_eq⟩ := Submodule.mem_sup.mp x.1.2
    let sP : P_M := ⟨s, Submodule.mem_sup_left hs⟩; let tP : P_M := ⟨t, Submodule.mem_sup_right ht⟩
    have hxP : (x : P_M) = sP + tP := Subtype.ext hx_eq.symm
    have hcomm_st : Commute (ρ sP) (ρ tP) := by
      have hbr0 : ⁅ρ sP, ρ tP⁆ = 0 := by
        rw [← LieHom.map_lie]
        have hst0 : ⁅sP, tP⁆ = 0 := Subtype.ext (by
          change ⁅s, t⁆ = 0; rw [← lie_skew s t, hcomm_TS t ht s hs, neg_zero])
        rw [hst0, map_zero]
      rw [Commute, SemiconjBy]; exact sub_eq_zero.mp hbr0
    have had_sS : (LieAlgebra.ad K S_M ⟨s, hs⟩).IsSemisimple := by
      let S_in_P : Submodule K P_M :=
        { carrier := { q : P_M | (q : M) ∈ S_M }, zero_mem' := S_M.zero_mem
          add_mem' := fun ha hb ↦ S_M.add_mem ha hb, smul_mem' := fun c {_} ha ↦ S_M.smul_mem c ha }
      have hS_inv : ∀ q ∈ S_in_P, LieAlgebra.ad K P_M (x : P_M) q ∈ S_in_P := fun q hq ↦ by
        change ⁅(x.1 : M), (q : M)⁆ ∈ S_M
        rw [← hx_eq, add_lie, hcomm_TS t ht (q : M) hq, add_zero]; exact S_M.lie_mem hs hq
      let eSP : S_in_P ≃ₗ[K] S_M :=
        { toFun := fun q ↦ ⟨q.1.1, q.2⟩
          invFun := fun s₁ ↦ ⟨⟨s₁.1, Submodule.mem_sup_left s₁.2⟩, s₁.2⟩
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
          left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl), right_inv := fun _ ↦ Subtype.ext rfl }
      refine (LinearEquiv.isSemisimple_iff ((LieAlgebra.ad K P_M (x : P_M)).restrict hS_inv)
        (LieAlgebra.ad K S_M ⟨s, hs⟩) eSP ?_).mp ((hT'_toric.2 x.1 x.2).restrict hS_inv)
      ext s₁; change ⁅(x.1 : M), (s₁.1 : M)⁆ = ⁅s, (s₁.1 : M)⁆
      rw [← hx_eq, add_lie, hcomm_TS t ht s₁.1 s₁.2, add_zero]
    let ρS_V : S_M →ₗ⁅K⁆ Module.End K V :=
      ρ.comp (LieSubalgebra.inclusion (fun _ hx ↦ Submodule.mem_sup_left hx))
    have hρS_inj : Function.Injective ρS_V := fun s₁ s₂ h ↦
      Subtype.ext (congrArg (fun q : P_M ↦ (q : M)) (hρ_inj h))
    have hρs_ss : (ρ sP).IsSemisimple :=
      (ρS_V.isSemisimple_apply_iff_isSemisimple_ad hρS_inj ⟨s, hs⟩).mpr had_sS
    have hρt_ss : (ρ tP).IsSemisimple := by
      let W_V : Submodule K M := V.map N_M.toSubmodule.subtype
      have hWV_inv : ∀ m ∈ W_V, LieAlgebra.ad K M t m ∈ W_V := by
        rintro _ ⟨v, hv, rfl⟩; exact ⟨⟨⁅t, (v : M)⁆, N_M.lie_mem v.2⟩, hV_T t ht v hv, rfl⟩
      let injV : V →ₗ[K] M := N_M.toSubmodule.subtype.comp V.subtype
      let eVW : V ≃ₗ[K] W_V :=
        (LinearEquiv.ofInjective injV (Subtype.val_injective.comp Subtype.val_injective)).trans
          (LinearEquiv.ofEq injV.range W_V (by ext m; simp [W_V, injV]))
      refine (LinearEquiv.isSemisimple_iff (ρ tP)
        ((LieAlgebra.ad K M t).restrict hWV_inv) eVW ?_).mpr ((had_TM t ht).1.restrict hWV_inv)
      ext v; rfl
    change (ρ (x : P_M)).IsSemisimple; rw [hxP, map_add]
    exact isSemisimple_add_of_commute hcomm_st hρs_ss hρt_ss
  rw [htoric_eq, ← hT'_rank, ← hfin_V]
  exact finrank_le_of_abelian_semisimple_end ρT' (hρ_inj.comp Subtype.val_injective) hρT'_ss

/-- Over an algebraically closed field `K` of characteristic zero, for every finite-dimensional
solvable Lie algebra `L` with nilradical `N := TauCeti.LieAlgebra.nilradical K L`, the dimension
of `L ⧸ N` does not exceed `dim (N ⧸ [N, N])`. -/
theorem finrank_quotient_nilradical_le_of_isSolvable {K L : Type*} [Field K] [CharZero K]
    [IsAlgClosed K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.IsSolvable L] :
    Module.finrank K (L ⧸ TauCeti.LieAlgebra.nilradical K L) ≤
      Module.finrank K
        (TauCeti.LieAlgebra.nilradical K L ⧸
          LieAlgebra.derivedSeries K (TauCeti.LieAlgebra.nilradical K L) 1) := by
  let N := TauCeti.LieAlgebra.nilradical K L
  have hQ_ab : IsLieAbelian (L ⧸ N) := by
    refine ⟨fun q₁ q₂ ↦ ?_⟩
    induction q₁ using Submodule.Quotient.induction_on with | H x =>
    induction q₂ using Submodule.Quotient.induction_on with | H y =>
    rw [← LieIdeal.mkQ_apply, ← LieIdeal.mkQ_apply, ← LieHom.map_lie, LieIdeal.mkQ_eq_zero]
    exact TauCeti.derivedSeries_le_nilradical_of_isSolvable
      (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (LieSubmodule.mem_top y))
  have _ : IsLieAbelian (L ⧸ N) := hQ_ab
  have hQ_ss : ∀ q : L ⧸ N, (LieAlgebra.ad K (L ⧸ N) q).IsSemisimple := fun q ↦ by
    have had0 : LieAlgebra.ad K (L ⧸ N) q = 0 := by
      ext y; rw [LieAlgebra.ad_apply, LinearMap.zero_apply]; exact hQ_ab.trivial q y
    rw [had0]; exact Module.End.isSemisimple_zero
  rw [← toricRank_eq_finrank_of_isLieAbelian K (L ⧸ N) hQ_ss]
  exact toricRank_quotient_nilradical_le (isExactLieAlgebra_of_isSolvable K L)

end ToricRankBound

end Papers.arxiv_2203_10271

end
