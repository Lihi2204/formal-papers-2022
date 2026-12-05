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
public import Mathlib.Algebra.Lie.Semisimple.Defs
public import Mathlib.Algebra.Lie.Solvable
public import Papers.arxiv_2203_10271.Defs
public import TauCeti.Algebra.Lie.Nilradical
public import TauCeti.Algebra.Lie.SemiDirect.Basic

import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.IdealOperations
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.Semisimple.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Papers.arxiv_2203_10271.Structure
import TauCeti.Algebra.Lie.Basic
import TauCeti.Algebra.Lie.HighestWeight.CompleteReducibility
import TauCeti.Algebra.Lie.Killing.JordanDecomposition.Representation
import TauCeti.Algebra.Lie.LeviDecomposition.Solvable
import TauCeti.Algebra.Lie.Reductive.Basic
import TauCeti.Algebra.Lie.Sl2.Basic
import TauCeti.Algebra.Lie.Sl2.Killing
import TauCeti.Algebra.Lie.Solvable.Basic

/-!
# Semidirect Extensions, Exactness Equivalences, and Non-Exact Unboundedness

This module formalizes the semidirect extension constructions from toric and reductive
subalgebras of $\mathrm{Der}(N)$, the characterization of exact Lie algebras via the solvable
radical, and the absence of maximal non-exact nilradical extensions, following V. V. Gorbatsevich,
*On maximal extensions of nilpotent Lie algebras* (`arXiv:2203.10271v1`).

## Main results

* `Papers.arxiv_2203_10271.isSolvableExtension_semiDirectSum_toric`: the semidirect sum
  $N \rtimes T$ of a finite-dimensional nilpotent Lie algebra $N$ with an abelian subalgebra $T$
  of semisimple derivations in $\mathrm{Der}(N)$ is a solvable extension of $N$.
* `Papers.arxiv_2203_10271.isNilradicalExtension_semiDirectSum_reductive` and
  `Papers.arxiv_2203_10271.isExactLieAlgebra_semiDirectSum_reductive`: the semidirect sum
  $N \rtimes (S \oplus T)$ with a reductive subalgebra of $\mathrm{Der}(N)$ is an exact
  nilradical extension of $N$ (standard extension of $N$).
* `Papers.arxiv_2203_10271.isExactLieAlgebra_iff_trivial_kernel_radical` and
  `Papers.arxiv_2203_10271.isExactLieAlgebra_of_isSolvable`: exactness is equivalent to
  triviality of the kernel of the Levi factor's adjoint action on the solvable radical, and holds
  automatically for solvable Lie algebras.
* `Papers.arxiv_2203_10271.not_isExactLieAlgebra_prod_of_nontrivial`,
  `Papers.arxiv_2203_10271.not_isInclusionMaximalExtension`, and
  `Papers.arxiv_2203_10271.not_isDimensionMaximalExtension`: direct products with nontrivial
  semisimple Lie algebras are never exact, so no nilpotent Lie algebra admits an inclusion-maximal
  or dimension-maximal arbitrary nilradical extension.

## Source correspondence

* Introduction of Gorbatsevich (`arXiv:2203.10271v1`): solvable extensions $N \rtimes T$ from
  toric derivation subalgebras, exactness equivalence on the solvable radical, and absence of
  maximal non-exact extensions via direct sums with semisimple Lie algebras.
* Section 3 of Gorbatsevich (`arXiv:2203.10271v1`): standard exact extensions
  $S + T + N$ from reductive subalgebras of $\mathrm{Der}(N)$.

## Formalization Notes

None for the results in this module.
-/

public section

namespace Papers.arxiv_2203_10271

open LieAlgebra LieModule Module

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

/-! ### 1. Semidirect extensions from toric and reductive subalgebras of $\mathrm{Der}(N)$ -/

section DerivationExtensions

private def semiDirectKerProjrEquiv {K N B : Type*} [Field K]
    [LieRing N] [LieAlgebra K N] [LieRing B] [LieAlgebra K B]
    (f : B →ₗ⁅K⁆ LieDerivation K N N) : (LieAlgebra.SemiDirectSum.projr f).ker ≃ₗ⁅K⁆ N where
  toFun z := z.1.left
  invFun n := ⟨LieAlgebra.SemiDirectSum.inl f n, rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' {z₁ z₂} := by
    have hb₁ : z₁.1.right = 0 := z₁.2; have hb₂ : z₂.1.right = 0 := z₂.2
    change ⁅z₁.1.left, z₂.1.left⁆ + f z₁.1.right z₂.1.left -
      f z₂.1.right z₁.1.left = ⁅z₁.1.left, z₂.1.left⁆
    simp [hb₁, hb₂]
  left_inv := fun ⟨⟨l, b⟩, hb⟩ ↦ by have hb0 : b = 0 := hb; subst hb0; rfl
  right_inv _ := rfl

private theorem semiDirectSum_right_eq_zero_of_isSemisimple_of_mem_nilradical
    {K N B : Type*} [Field K] [LieRing N] [LieAlgebra K N] [LieRing.IsNilpotent N]
    [LieRing B] [LieAlgebra K B] (f : B →ₗ⁅K⁆ LieDerivation K N N)
    {z : N ⋊⁅f⁆ B} (hz : z ∈ TauCeti.LieAlgebra.nilradical K (N ⋊⁅f⁆ B))
    (hss : Module.End.IsSemisimple ((f z.right : LieDerivation K N N) : Module.End K N)) :
    f z.right = 0 := by
  obtain ⟨k, hk⟩ := TauCeti.LieAlgebra.isNilpotent_ad_of_mem_nilradical hz
  let g : Module.End K N :=
    (LieAlgebra.ad K N z.left : Module.End K N) +
      ((f z.right : LieDerivation K N N) : Module.End K N)
  have hiter : ∀ (m : ℕ) (u : N),
      (((LieAlgebra.ad K (N ⋊⁅f⁆ B) z : Module.End K (N ⋊⁅f⁆ B)) ^ m)
        (LieAlgebra.SemiDirectSum.inl f u)).left = (g ^ m) u := fun m ↦ by
    induction m with
    | zero => intro u; rfl
    | succ m ih =>
      intro u; rw [pow_succ', mul_apply_eq_comp, LieAlgebra.ad_apply]
      have hr0 : (((LieAlgebra.ad K (N ⋊⁅f⁆ B) z : Module.End K (N ⋊⁅f⁆ B)) ^ m)
          (LieAlgebra.SemiDirectSum.inl f u)).right = 0 := by
        clear ih
        induction m with
        | zero => rfl
        | succ m ih' =>
          rw [pow_succ', mul_apply_eq_comp, LieAlgebra.ad_apply]; change ⁅z.right, _⁆ = 0
          rw [ih', lie_zero]
      have hstep : ⁅z, ((LieAlgebra.ad K (N ⋊⁅f⁆ B) z : Module.End K (N ⋊⁅f⁆ B)) ^ m)
          (LieAlgebra.SemiDirectSum.inl f u)⁆.left =
          g (((LieAlgebra.ad K (N ⋊⁅f⁆ B) z : Module.End K (N ⋊⁅f⁆ B)) ^ m)
            (LieAlgebra.SemiDirectSum.inl f u)).left := by
        change ⁅z.left, _⁆ + f z.right _ - f _ z.left = _
        rw [hr0, map_zero, LieDerivation.coe_zero, Pi.zero_apply, sub_zero]; rfl
      rw [hstep, ih u, ← mul_apply_eq_comp, ← pow_succ']
  have hgnil : IsNilpotent g := ⟨k, LinearMap.ext fun u ↦ by
    rw [← hiter k u, hk, LinearMap.zero_apply]; rfl⟩
  exact eq_zero_of_derivation_isSemisimple_of_add_ad_isNilpotent (f z.right) hss z.left hgnil

/-- The semidirect sum $N \rtimes T$ of a finite-dimensional nilpotent Lie algebra $N$ with an
abelian subalgebra $T \subseteq \mathrm{Der}(N)$ consisting of semisimple derivations is a
solvable extension of $N$. -/
theorem isSolvableExtension_semiDirectSum_toric {K N : Type*} [Field K]
    [LieRing N] [LieAlgebra K N] [FiniteDimensional K N] [LieRing.IsNilpotent N]
    (T : LieSubalgebra K (LieDerivation K N N)) (hTab : IsLieAbelian T)
    (hTss : ∀ D ∈ T, Module.End.IsSemisimple (D : Module.End K N)) :
    IsSolvableExtension K N (N ⋊⁅T.incl⁆ T) := by
  have _ : FiniteDimensional K (LieDerivation K N N) := finiteDimensional_lieDerivation
  have _ : FiniteDimensional K T := inferInstance
  have _ : LieAlgebra.IsSolvable T := LieAlgebra.ofAbelianIsSolvable T
  refine ⟨⟨inferInstance, ⟨?_⟩⟩, inferInstance⟩
  let L := N ⋊⁅T.incl⁆ T
  let I : LieIdeal K L := (LieAlgebra.SemiDirectSum.projr T.incl).ker
  let eI : I ≃ₗ⁅K⁆ N := semiDirectKerProjrEquiv T.incl
  have hI_nil : LieRing.IsNilpotent I := eI.injective.lieAlgebra_isNilpotent
  have hI_eq : TauCeti.LieAlgebra.nilradical K L = I := le_antisymm
    (fun z hz ↦ Subtype.ext (semiDirectSum_right_eq_zero_of_isSemisimple_of_mem_nilradical
      T.incl hz (hTss z.right.1 z.right.2))) (LieIdeal.le_nilradical K L I hI_nil)
  exact (LieEquiv.ofEq (TauCeti.LieAlgebra.nilradical K L).toLieSubalgebra
    I.toLieSubalgebra (congrArg (fun J : LieIdeal K L ↦ (J : Set L)) hI_eq)).trans eI

private theorem innerDeriv_ideal_disjoint_semisimple {K N : Type*} [Field K]
    [LieRing N] [LieAlgebra K N] [FiniteDimensional K N] [LieRing.IsNilpotent N]
    (S : LieSubalgebra K (LieDerivation K N N)) [LieAlgebra.IsSemisimple K S]
    {s : LieDerivation K N N} (hs : s ∈ S) {n : N}
    (hinner : s = LieDerivation.ad K N n) : s = 0 := by
  have _ : FiniteDimensional K (LieDerivation K N N) := finiteDimensional_lieDerivation
  have _ : FiniteDimensional K S := inferInstance
  have _ : LieAlgebra.HasTrivialRadical K S := inferInstance
  let IDer : LieIdeal K (LieDerivation K N N) := (LieDerivation.ad K N).idealRange
  have _ : LieRing.IsNilpotent IDer := by
    let φ : N →ₗ⁅K⁆ IDer :=
      { toFun := fun a ↦ ⟨LieDerivation.ad K N a, LieDerivation.mem_ad_idealRange_iff.mpr ⟨a, rfl⟩⟩
        map_add' := fun a b ↦ Subtype.ext (map_add _ a b)
        map_smul' := fun c a ↦ Subtype.ext (map_smul _ c a)
        map_lie' := fun {a b} ↦ Subtype.ext (LieHom.map_lie _ a b) }
    have hφ_surj : Function.Surjective φ := by
      rintro ⟨_, hD⟩; obtain ⟨a, rfl⟩ := LieDerivation.mem_ad_idealRange_iff.mp hD; exact ⟨a, rfl⟩
    exact hφ_surj.lieAlgebra_isNilpotent
  let J_S : LieIdeal K S := IDer.comap S.incl
  have _ : LieRing.IsNilpotent J_S :=
    (S.incl.lieIdealComap_injective IDer Subtype.val_injective).lieAlgebra_isNilpotent
  have hJS_bot : J_S = ⊥ := LieAlgebra.HasTrivialRadical.eq_bot_of_isSolvable J_S
  have hs_JS : (⟨s, hs⟩ : S) ∈ J_S := LieDerivation.mem_ad_idealRange_iff.mpr ⟨n, hinner.symm⟩
  rw [hJS_bot, LieSubmodule.mem_bot] at hs_JS; exact congrArg Subtype.val hs_JS

private noncomputable def reductiveSubalgebraEquivProd {K L : Type*} [Field K]
    [LieRing L] [LieAlgebra K L]
    (P S T : LieSubalgebra K L) (hP : S ⊔ T = P)
    [LieAlgebra.IsSemisimple K S]
    (hcomm : ∀ t ∈ T, ∀ s ∈ S, ⁅t, s⁆ = 0) : (S × T) ≃ₗ⁅K⁆ P := by
  have hdisj : Disjoint S.toSubmodule T.toSubmodule := by
    refine disjoint_iff.mpr (le_bot_iff.mp fun x ⟨hxS, hxT⟩ ↦ ?_); rw [Submodule.mem_bot]
    have hxZ : (⟨x, hxS⟩ : S) ∈ LieAlgebra.center K S :=
      (LieModule.mem_maxTrivSubmodule K S S ⟨x, hxS⟩).2 fun s ↦ Subtype.ext (by
        change ⁅s.1, x⁆ = 0; rw [← lie_skew s.1 x, hcomm x hxT s.1 s.2, neg_zero])
    rw [LieAlgebra.center_eq_bot K S, LieSubmodule.mem_bot] at hxZ; exact congrArg Subtype.val hxZ
  have hsup : S.toSubmodule ⊔ T.toSubmodule = P.toSubmodule := by
    rw [← hP]; refine le_antisymm (sup_le (fun x (hx : x ∈ S) ↦ (le_sup_left : S ≤ S ⊔ T) hx)
      (fun x (hx : x ∈ T) ↦ (le_sup_right : T ≤ S ⊔ T) hx)) ?_
    let M_ST : LieSubalgebra K L := lieSubalgebraSup S T hcomm
    exact (sup_le (fun x (hx : x ∈ S) ↦ Submodule.mem_sup_left hx)
      (fun x (hx : x ∈ T) ↦ Submodule.mem_sup_right hx) : S ⊔ T ≤ M_ST)
  refine
    { toFun := fun q ↦ ⟨q.1.1 + q.2.1, show q.1.1 + q.2.1 ∈ P.toSubmodule by
        rw [← hsup]; exact Submodule.add_mem _
          (Submodule.mem_sup_left q.1.2) (Submodule.mem_sup_right q.2.2)⟩
      invFun := fun p ↦
        let hp : (p : L) ∈ S.toSubmodule ⊔ T.toSubmodule := hsup ▸ p.2
        (⟨(Submodule.mem_sup.mp hp).choose, (Submodule.mem_sup.mp hp).choose_spec.1⟩,
         ⟨(Submodule.mem_sup.mp hp).choose_spec.2.choose,
          (Submodule.mem_sup.mp hp).choose_spec.2.choose_spec.1⟩)
      map_add' := fun q₁ q₂ ↦ Subtype.ext (by
        change (q₁.1.1 + q₂.1.1) + (q₁.2.1 + q₂.2.1) = (q₁.1.1 + q₁.2.1) + (q₂.1.1 + q₂.2.1); abel)
      map_smul' := fun c q ↦ Subtype.ext (by
        change c • q.1.1 + c • q.2.1 = c • (q.1.1 + q.2.1); rw [smul_add])
      map_lie' := fun {q₁ q₂} ↦ Subtype.ext (by
        change ⁅q₁.1.1, q₂.1.1⁆ + ⁅q₁.2.1, q₂.2.1⁆ = ⁅q₁.1.1 + q₁.2.1, q₂.1.1 + q₂.2.1⁆
        rw [add_lie, lie_add, lie_add, hcomm q₁.2.1 q₁.2.2 q₂.1.1 q₂.1.2,
          ← lie_skew q₁.1.1 q₂.2.1, hcomm q₂.2.1 q₂.2.2 q₁.1.1 q₁.1.2]; abel)
      left_inv := fun q ↦ by
        let p : P := ⟨q.1.1 + q.2.1, show q.1.1 + q.2.1 ∈ P.toSubmodule by
          rw [← hsup]; exact Submodule.add_mem _
            (Submodule.mem_sup_left q.1.2) (Submodule.mem_sup_right q.2.2)⟩
        have hp : (p : L) ∈ S.toSubmodule ⊔ T.toSubmodule := hsup ▸ p.2
        have hsub : (Submodule.mem_sup.mp hp).choose - q.1.1 =
            q.2.1 - (Submodule.mem_sup.mp hp).choose_spec.2.choose :=
          sub_eq_sub_iff_add_eq_add.mpr
            ((Submodule.mem_sup.mp hp).choose_spec.2.choose_spec.2.trans (add_comm q.1.1 q.2.1))
        have hs0 : (Submodule.mem_sup.mp hp).choose - q.1.1 = 0 :=
          (Submodule.mem_bot _).mp (hdisj.le_bot
            ⟨S.sub_mem (Submodule.mem_sup.mp hp).choose_spec.1 q.1.2,
             hsub ▸ T.sub_mem q.2.2 (Submodule.mem_sup.mp hp).choose_spec.2.choose_spec.1⟩)
        ext : 1
        · exact Subtype.ext (sub_eq_zero.mp hs0)
        · rw [hs0] at hsub; exact Subtype.ext (sub_eq_zero.mp hsub.symm).symm
      right_inv := fun p ↦ Subtype.ext
        (Submodule.mem_sup.mp
          (hsup ▸ p.2 : (p : L) ∈ S.toSubmodule ⊔ T.toSubmodule)).choose_spec.2.choose_spec.2 }

/-- The semidirect sum $N \rtimes P$ of a finite-dimensional nilpotent Lie algebra $N$ with a
reductive subalgebra $P = S \sqcup T \subseteq \mathrm{Der}(N)$ (where $S$ is semisimple, $T$ is
a subalgebra consisting of semisimple derivations—such as a central toric subalgebra—and
$[T, S] = 0$) is a nilradical extension of $N$. -/
theorem isNilradicalExtension_semiDirectSum_reductive {K N : Type*} [Field K]
    [LieRing N] [LieAlgebra K N] [FiniteDimensional K N] [LieRing.IsNilpotent N]
    (P S T : LieSubalgebra K (LieDerivation K N N)) (hP : S ⊔ T = P)
    (hS : LieAlgebra.IsSemisimple K S)
    (hTss : ∀ D ∈ T, Module.End.IsSemisimple (D : Module.End K N))
    (hcomm : ∀ t ∈ T, ∀ s ∈ S, ⁅t, s⁆ = 0) : IsNilradicalExtension K N (N ⋊⁅P.incl⁆ P) := by
  have _ : FiniteDimensional K (LieDerivation K N N) := finiteDimensional_lieDerivation
  have _ : FiniteDimensional K P := inferInstance
  have _ : FiniteDimensional K S := inferInstance
  have _ : FiniteDimensional K T := inferInstance
  have _ : LieAlgebra.IsSemisimple K S := hS
  have _ : LieAlgebra.HasTrivialRadical K S := inferInstance
  refine ⟨inferInstance, ⟨?_⟩⟩
  let L := N ⋊⁅P.incl⁆ P
  let I : LieIdeal K L := (LieAlgebra.SemiDirectSum.projr P.incl).ker
  let eI : I ≃ₗ⁅K⁆ N := semiDirectKerProjrEquiv P.incl
  have hI_nil : LieRing.IsNilpotent I := eI.injective.lieAlgebra_isNilpotent
  let eP : (S × T) ≃ₗ⁅K⁆ P := reductiveSubalgebraEquivProd P S T hP hcomm
  have hI_eq : TauCeti.LieAlgebra.nilradical K L = I := by
    refine le_antisymm (fun z hz ↦ ?_) (LieIdeal.le_nilradical K L I hI_nil)
    let J_P : LieIdeal K P :=
      (TauCeti.LieAlgebra.nilradical K L).map (LieAlgebra.SemiDirectSum.projr P.incl)
    have _ : LieRing.IsNilpotent J_P :=
      LieIdeal.isNilpotent_map_of_surjective _ (LieAlgebra.SemiDirectSum.projr P.incl)
        (fun p ↦ ⟨LieAlgebra.SemiDirectSum.inr P.incl p, rfl⟩)
        (TauCeti.LieAlgebra.nilradicalIsNilpotent K L)
    let πS : P →ₗ⁅K⁆ S := (LieHom.fst K S T).comp eP.symm.toLieHom
    have _ : LieAlgebra.IsSolvable (J_P.map πS) :=
      LieIdeal.isSolvable_map πS J_P (Prod.fst_surjective.comp eP.symm.surjective)
    have hJP_S_bot : J_P.map πS = ⊥ := LieAlgebra.HasTrivialRadical.eq_bot_of_isSolvable _
    have hπS_z : πS z.right = 0 :=
      (LieSubmodule.mem_bot _).mp (hJP_S_bot ▸ LieIdeal.mem_map (LieIdeal.mem_map hz))
    have hz_inT : z.right.1 ∈ T := by
      let tT : T := (eP.symm z.right).2
      have h3 : z.right = eP (0, tT) := eP.symm.injective (by
        change eP.symm z.right = eP.symm (eP (0, tT))
        rw [eP.symm_apply_apply]; exact Prod.ext hπS_z rfl)
      have h3' : z.right.1 = 0 + tT.1 := congrArg Subtype.val h3
      rw [h3', zero_add]; exact tT.2
    exact Subtype.ext (semiDirectSum_right_eq_zero_of_isSemisimple_of_mem_nilradical
      P.incl hz (hTss z.right.1 hz_inT))
  exact (LieEquiv.ofEq (TauCeti.LieAlgebra.nilradical K L).toLieSubalgebra
    I.toLieSubalgebra (congrArg (fun J : LieIdeal K L ↦ (J : Set L)) hI_eq)).trans eI

/-- The semidirect sum $N \rtimes P$ of a finite-dimensional nilpotent Lie algebra $N$ with a
reductive subalgebra $P = S \sqcup T \subseteq \mathrm{Der}(N)$ (where $S$ is semisimple, $T$ is
a subalgebra consisting of semisimple derivations—such as a central toric subalgebra—and
$[T, S] = 0$) is an exact Lie algebra (a standard extension of $N$). -/
theorem isExactLieAlgebra_semiDirectSum_reductive {K N : Type*} [Field K]
    [LieRing N] [LieAlgebra K N] [FiniteDimensional K N] [LieRing.IsNilpotent N]
    (P S T : LieSubalgebra K (LieDerivation K N N)) (hP : S ⊔ T = P)
    (hS : LieAlgebra.IsSemisimple K S)
    (hTss : ∀ D ∈ T, Module.End.IsSemisimple (D : Module.End K N))
    (hcomm : ∀ t ∈ T, ∀ s ∈ S, ⁅t, s⁆ = 0) : IsExactLieAlgebra K (N ⋊⁅P.incl⁆ P) := by
  have _ : FiniteDimensional K (LieDerivation K N N) := finiteDimensional_lieDerivation
  have _ : FiniteDimensional K P := inferInstance
  have _ : FiniteDimensional K S := inferInstance
  have _ : FiniteDimensional K T := inferInstance
  have _ : LieAlgebra.IsSemisimple K S := hS
  let L := N ⋊⁅P.incl⁆ P
  let I : LieIdeal K L := (LieAlgebra.SemiDirectSum.projr P.incl).ker
  let eI : I ≃ₗ⁅K⁆ N := semiDirectKerProjrEquiv P.incl
  have hI_nil : LieRing.IsNilpotent I := eI.injective.lieAlgebra_isNilpotent
  have hI_le_nil : I ≤ TauCeti.LieAlgebra.nilradical K L := LieIdeal.le_nilradical K L I hI_nil
  let eP : (S × T) ≃ₗ⁅K⁆ P := reductiveSubalgebraEquivProd P S T hP hcomm
  refine ⟨inferInstance, fun S' hS' s' hs' hcent ↦ ?_⟩
  have hinner : s'.right.1 = LieDerivation.ad K N (-s'.left) := by
    refine LieDerivation.ext fun u ↦ ?_
    have hleft : ⁅s', LieAlgebra.SemiDirectSum.inl P.incl u⁆.left = 0 :=
      congrArg LieAlgebra.SemiDirectSum.left
        (hcent (LieAlgebra.SemiDirectSum.inl P.incl u) (hI_le_nil rfl))
    change ⁅s'.left, u⁆ + s'.right.1 u - (0 : LieDerivation K N N) s'.left = 0 at hleft
    rw [LieDerivation.coe_zero, Pi.zero_apply, sub_zero, add_eq_zero_iff_eq_neg] at hleft
    change s'.right.1 u = ((LieDerivation.ad K N (-s'.left) : LieDerivation K N N) : N →ₗ[K] N) u
    rw [LieDerivation.coe_ad_apply_eq_ad_apply, LieAlgebra.ad_apply, neg_lie, hleft, neg_neg]
  let sS : S := (eP.symm s'.right).1
  let tT : T := (eP.symm s'.right).2
  have hs'_decomp : s'.right.1 = sS.1 + tT.1 :=
    congrArg Subtype.val (eP.apply_symm_apply s'.right).symm
  have hsS_zero : sS = 0 := by
    apply Subtype.ext
    have hbr_zero : ∀ x ∈ S, ⁅x, sS.1⁆ = 0 := fun x hx ↦ by
      have heq : ⁅x, sS.1⁆ = LieDerivation.ad K N (x (-s'.left)) := by
        calc ⁅x, sS.1⁆ = ⁅x, sS.1 + tT.1⁆ := by
              rw [lie_add, ← lie_skew x tT.1, hcomm tT.1 tT.2 x hx, neg_zero, add_zero]
          _ = ⁅x, LieDerivation.ad K N (-s'.left)⁆ := by rw [← hs'_decomp, hinner]
          _ = LieDerivation.ad K N (x (-s'.left)) := LieDerivation.lie_der_ad_eq_ad_der x (-s'.left)
      exact innerDeriv_ideal_disjoint_semisimple S (S.lie_mem hx sS.2) heq
    have hsZ : sS ∈ LieAlgebra.center K S :=
      (LieModule.mem_maxTrivSubmodule K S S sS).2 fun x ↦ Subtype.ext (hbr_zero x.1 x.2)
    rw [LieAlgebra.center_eq_bot K S, LieSubmodule.mem_bot] at hsZ; exact congrArg Subtype.val hsZ
  have htT_eq : tT.1 = LieDerivation.ad K N (-s'.left) := by
    rw [← hinner, hs'_decomp, hsS_zero, ZeroMemClass.coe_zero, zero_add]
  have htT_zero : tT = 0 := by
    apply Subtype.ext
    refine eq_zero_of_derivation_isSemisimple_of_add_ad_isNilpotent tT.1 (hTss tT.1 tT.2) s'.left ?_
    have hsum0 : (LieAlgebra.ad K N s'.left : Module.End K N) + (tT.1 : Module.End K N) = 0 := by
      ext u; rw [LinearMap.add_apply, LinearMap.zero_apply, LieAlgebra.ad_apply, htT_eq,
        LieDerivation.coe_ad_apply_eq_ad_apply, LieAlgebra.ad_apply, neg_lie, add_neg_cancel]
    rw [hsum0]; exact IsNilpotent.zero
  have hs'_right0 : s'.right = 0 := by
    have h0 : eP.symm s'.right = 0 := Prod.ext hsS_zero htT_zero
    rw [← eP.apply_symm_apply s'.right, h0, map_zero]
  have hs'_rad : s' ∈ LieAlgebra.radical K L :=
    TauCeti.LieAlgebra.nilradical_le_radical K L (hI_le_nil hs'_right0)
  exact (Submodule.mem_bot _).mp (hS'.disjoint.le_bot ⟨hs'_rad, hs'⟩)

end DerivationExtensions

/-! ### 2. Exactness equivalences and unboundedness of non-exact extensions -/

section ExactnessProperties

/-- Over a field of characteristic zero, a finite-dimensional Lie algebra `L` is exact if and
only if for every Levi complement `S` of `LieAlgebra.radical K L`, the kernel of the adjoint
action of `S` on `LieAlgebra.radical K L` is trivial. -/
theorem isExactLieAlgebra_iff_trivial_kernel_radical (K L : Type*) [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] :
    IsExactLieAlgebra K L ↔ ∀ S : LieSubalgebra K L,
      IsCompl (LieAlgebra.radical K L).toSubmodule S.toSubmodule →
        ∀ s ∈ S, (∀ r ∈ LieAlgebra.radical K L, ⁅s, r⁆ = 0) → s = 0 := by
  refine ⟨fun hExact S hS s hs hcentR ↦ hExact.2 S hS s hs fun n hn ↦
    hcentR n (TauCeti.LieAlgebra.nilradical_le_radical K L hn), fun hRad ↦ ⟨inferInstance, ?_⟩⟩
  intro S hS s hs hcentN
  let R := LieAlgebra.radical K L
  have _ : LieAlgebra.IsSemisimple K S :=
    isSemisimple_of_lieEquiv_toric (R.quotientEquivOfIsCompl S hS)
  let M₁ : LieSubmodule K S R := ⁅(⊤ : LieIdeal K S), (⊤ : LieSubmodule K S R)⁆
  obtain ⟨W, hW⟩ := TauCeti.exists_isCompl_of_isKilling M₁
  refine hRad S hS s hs fun r hr ↦ ?_
  obtain ⟨m, hm, w, hw, hmw⟩ := Submodule.mem_sup.mp
    (hW.codisjoint.eq_top ▸ Submodule.mem_top : (⟨r, hr⟩ : R) ∈ M₁ ⊔ W)
  have hm_nil : (m.1 : L) ∈ TauCeti.LieAlgebra.nilradical K L := by
    have hm' : m ∈ M₁ := hm
    rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hm'
    refine Submodule.span_induction
      (p := fun (z : R) _ ↦ (z.1 : L) ∈ TauCeti.LieAlgebra.nilradical K L)
      (fun _ h ↦ ?_) (zero_mem _) (fun _ _ _ _ ha hb ↦ add_mem ha hb)
      (fun t _ _ ha ↦ Submodule.smul_mem _ t ha) hm'
    obtain ⟨s₁, -, u, -, rfl⟩ := h
    exact lie_radical_le_nilradical K L
      (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top (s₁ : L)) u.2)
  have hw_cent : ⁅s, (w.1 : L)⁆ = 0 := congrArg Subtype.val
    ((LieSubmodule.mem_bot _).mp (hW.disjoint.le_bot ⟨LieSubmodule.lie_mem_lie
      (LieSubmodule.mem_top (⟨s, hs⟩ : S)) (LieSubmodule.mem_top w), W.lie_mem hw⟩))
  have hr_eq : r = m.1 + w.1 := (congrArg Subtype.val hmw).symm
  rw [hr_eq, lie_add, hcentN m.1 hm_nil, hw_cent, add_zero]

/-- Every finite-dimensional solvable Lie algebra over a field is exact. -/
theorem isExactLieAlgebra_of_isSolvable (K L : Type*) [Field K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.IsSolvable L] :
    IsExactLieAlgebra K L := by
  refine ⟨inferInstance, fun S hS s hs _ ↦ ?_⟩
  have htop_mem : (⊤ : LieIdeal K L) ∈ { I : LieIdeal K L | LieAlgebra.IsSolvable I } :=
    (LieAlgebra.solvable_iff_equiv_solvable LieSubalgebra.topEquiv).mpr ‹LieAlgebra.IsSolvable L›
  have hrad : LieAlgebra.radical K L = ⊤ := eq_top_iff.mpr (le_sSup htop_mem)
  have hdisj := hS.disjoint; rw [hrad, LieSubmodule.top_toSubmodule] at hdisj
  exact (Submodule.mem_bot _).mp (hdisj.le_bot ⟨Submodule.mem_top, hs⟩)

/-- Over a field of characteristic zero, the direct product `S × L₀` of a nontrivial
finite-dimensional semisimple Lie algebra `S` and any finite-dimensional Lie algebra `L₀` is
never exact. -/
theorem not_isExactLieAlgebra_prod_of_nontrivial (K S L₀ : Type*) [Field K] [CharZero K]
    [LieRing S] [LieAlgebra K S] [FiniteDimensional K S]
    [LieAlgebra.IsSemisimple K S] [Nontrivial S]
    [LieRing L₀] [LieAlgebra K L₀] [FiniteDimensional K L₀] :
    ¬ IsExactLieAlgebra K (S × L₀) := by
  intro hExact
  obtain ⟨S₀, hS₀⟩ := TauCeti.exists_leviComplement K L₀
  let R₀ := LieAlgebra.radical K L₀
  have _ : LieAlgebra.IsSemisimple K S₀ :=
    isSemisimple_of_lieEquiv_toric (R₀.quotientEquivOfIsCompl S₀ hS₀)
  let R_prod : LieIdeal K (S × L₀) := R₀.map (LieHom.inr K S L₀)
  have hR_prod_mem : ∀ p : S × L₀, p ∈ R_prod ↔ p.1 = 0 ∧ p.2 ∈ R₀ := by
    intro p
    let J : LieIdeal K (S × L₀) :=
      { carrier := { q : S × L₀ | q.1 = 0 ∧ q.2 ∈ R₀ }, zero_mem' := ⟨rfl, R₀.zero_mem⟩
        add_mem' := fun ha hb ↦ ⟨by simp [ha.1, hb.1], R₀.add_mem ha.2 hb.2⟩
        smul_mem' := fun r {_} ha ↦ ⟨by simp [ha.1], R₀.smul_mem r ha.2⟩
        lie_mem := fun {_ _} hb ↦ ⟨by simp [hb.1], R₀.lie_mem hb.2⟩ }
    refine ⟨fun hp ↦ (LieIdeal.map_le_iff_le_comap (J := J).mpr fun y hy ↦
        show (LieHom.inr K S L₀ y).1 = 0 ∧ (LieHom.inr K S L₀ y).2 ∈ R₀ from ⟨rfl, hy⟩) hp,
      fun ⟨h1, h2⟩ ↦ (Prod.ext h1 rfl : p = (0, p.2)) ▸ LieIdeal.mem_map h2⟩
  let S_prod : LieSubalgebra K (S × L₀) :=
    { carrier := { p : S × L₀ | p.2 ∈ S₀ }, zero_mem' := S₀.zero_mem
      add_mem' := fun ha hb ↦ S₀.add_mem ha hb, smul_mem' := fun r {_} ha ↦ S₀.smul_mem r ha
      lie_mem' := fun ha hb ↦ S₀.lie_mem ha hb }
  have hCompl_prod : IsCompl R_prod.toSubmodule S_prod.toSubmodule := by
    refine ⟨disjoint_iff.mpr (le_bot_iff.mp fun p ⟨hpR, hpS⟩ ↦ ?_),
      codisjoint_iff.mpr (eq_top_iff.mpr fun p _ ↦ ?_)⟩
    · obtain ⟨hp1, hp2⟩ := (hR_prod_mem p).mp hpR
      exact Prod.ext hp1 ((Submodule.mem_bot _).mp (hS₀.disjoint.le_bot ⟨hp2, hpS⟩))
    · obtain ⟨r₀, hr₀, s₀, hs₀, hp2⟩ := Submodule.mem_sup.mp
        (hS₀.codisjoint.eq_top ▸ Submodule.mem_top : p.2 ∈ R₀.toSubmodule ⊔ S₀.toSubmodule)
      rw [← (Prod.ext (zero_add p.1) hp2 : ((0 : S), r₀) + (p.1, s₀) = p)]
      exact Submodule.add_mem _
        (Submodule.mem_sup_left ((hR_prod_mem ((0 : S), r₀)).mpr ⟨rfl, hr₀⟩))
        (Submodule.mem_sup_right hs₀)
  have _ : LieAlgebra.IsSolvable R_prod := by
    let eR : R₀ ≃ₗ⁅K⁆ R_prod :=
      { toFun := fun r ↦ ⟨((0 : S), (r : L₀)), LieIdeal.mem_map r.2⟩
        invFun := fun p ↦ ⟨p.1.2, ((hR_prod_mem p.1).mp p.2).2⟩
        map_add' := fun a b ↦ Subtype.ext (Prod.ext (add_zero 0).symm (R₀.coe_add a b))
        map_smul' := fun c a ↦ Subtype.ext (Prod.ext (smul_zero c).symm (R₀.coe_smul c a))
        map_lie' := fun {a b} ↦ Subtype.ext (LieHom.map_lie (LieHom.inr K S L₀) a b)
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun p ↦ Subtype.ext (Prod.ext ((hR_prod_mem p.1).mp p.2).1.symm rfl) }
    exact (LieAlgebra.solvable_iff_equiv_solvable eR).mp inferInstance
  let eS_prod : S_prod ≃ₗ⁅K⁆ S × S₀ :=
    { toFun := fun p ↦ (p.1.1, ⟨p.1.2, p.2⟩), invFun := fun q ↦ ⟨(q.1, q.2.1), q.2.2⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl, map_lie' := fun {_ _} ↦ rfl
      left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ rfl }
  have _ : LieAlgebra.IsSolvable ((LieAlgebra.radical K (S × S₀)).map (LieHom.fst K S S₀)) :=
    LieIdeal.isSolvable_map _ _ Prod.fst_surjective
  have _ : LieAlgebra.IsSolvable ((LieAlgebra.radical K (S × S₀)).map (LieHom.snd K S S₀)) :=
    LieIdeal.isSolvable_map _ _ Prod.snd_surjective
  have _ : LieAlgebra.HasTrivialRadical K (S × S₀) := ⟨eq_bot_iff.mpr fun q hq ↦
    (LieSubmodule.mem_bot _).mpr (Prod.ext
      ((LieSubmodule.mem_bot _).mp ((LieAlgebra.HasTrivialRadical.eq_bot_of_isSolvable
        ((LieAlgebra.radical K (S × S₀)).map (LieHom.fst K S S₀))) ▸
          LieIdeal.mem_map (f := LieHom.fst K S S₀) hq))
      ((LieSubmodule.mem_bot _).mp ((LieAlgebra.HasTrivialRadical.eq_bot_of_isSolvable
        ((LieAlgebra.radical K (S × S₀)).map (LieHom.snd K S S₀))) ▸
          LieIdeal.mem_map (f := LieHom.snd K S S₀) hq)))⟩
  have hR_prod_eq : R_prod = LieAlgebra.radical K (S × L₀) :=
    (LieAlgebra.hasTrivialRadical_quotient_iff R_prod).mp
      (LieAlgebra.hasTrivialRadical_of_equiv
        ((R_prod.quotientEquivOfIsCompl S_prod hCompl_prod).trans eS_prod).symm)
  rw [hR_prod_eq] at hCompl_prod; obtain ⟨s₀, hs₀_ne⟩ := exists_ne (0 : S)
  exact hs₀_ne (Prod.ext_iff.mp
    (hExact.2 S_prod hCompl_prod (s₀, (0 : L₀)) S₀.zero_mem fun n hn ↦ by
      obtain ⟨hn1, _⟩ := (hR_prod_mem n).mp
        (hR_prod_eq ▸ TauCeti.LieAlgebra.nilradical_le_radical K (S × L₀) hn)
      exact Prod.ext (by change ⁅s₀, n.1⁆ = 0; rw [hn1, lie_zero]) (zero_lie _))).1

/-- Over a field of characteristic zero, no finite-dimensional nilpotent Lie algebra admits an
inclusion-maximal nilradical extension. -/
theorem not_isInclusionMaximalExtension (K : Type u) (N : Type v) [Field K] [CharZero K]
    [LieRing N] [LieAlgebra K N]
    (L : Type w) [LieRing L] [LieAlgebra K L] : ¬ IsInclusionMaximalExtension K N L := by
  intro hMax; let S := LieAlgebra.SpecialLinear.sl (Fin 2) K
  have hsurj : Function.Surjective (LieHom.inl K L S) :=
    surjective_of_isInclusionMaximalExtension hMax
      (isNilradicalExtension_prod_of_hasTrivialRadical hMax.1)
      (LieHom.inl K L S) (fun _ _ h ↦ (Prod.ext_iff.mp h).1)
  have _ : Nontrivial S := Module.finrank_pos_iff.mp (by rw [TauCeti.finrank_sl]; norm_num)
  obtain ⟨s₀, hs₀⟩ := exists_ne (0 : S); obtain ⟨x, hx⟩ := hsurj ((0 : L), s₀)
  exact hs₀ (Prod.ext_iff.mp hx).2.symm

/-- Over a field of characteristic zero, no finite-dimensional nilpotent Lie algebra admits a
dimension-maximal nilradical extension. -/
theorem not_isDimensionMaximalExtension (K : Type u) (N : Type v) [Field K] [CharZero K]
    [LieRing N] [LieAlgebra K N]
    (L : Type w) [LieRing L] [LieAlgebra K L] : ¬ IsDimensionMaximalExtension K N L :=
  fun hMax ↦ not_isInclusionMaximalExtension K N L hMax.isInclusionMaximalExtension

end ExactnessProperties

end Papers.arxiv_2203_10271

end
