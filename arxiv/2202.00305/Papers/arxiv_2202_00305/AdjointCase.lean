module

public import Papers.arxiv_2202_00305.Structure
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import Mathlib.Algebra.Lie.CartanCriterion
import TauCeti.Algebra.Lie.HighestWeight.CompleteReducibility
import TauCeti.Algebra.Lie.Schur

/-!
# Adjoint Case for Local Derivations on Semisimple Right Leibniz Algebras

This module formalizes the adjoint cross-term analysis and Lemma 2.2 of Ivan
Kaygorodov, Karimbergen Kudaybergenov, and Inomjon Yuldashev, *Local derivations of semisimple
Leibniz algebras* (`arXiv:2202.00305v2`), generalized cleanly to arbitrary finite-dimensional
semisimple Lie algebras `S` over an algebraically closed field `K` of characteristic zero acting on
finite families `V : κ → Type*` of nontrivial irreducible `S`-modules.

When `S` is semisimple (not necessarily simple), an irreducible summand `V k` is in the adjoint
case whenever it admits a nonzero `S`-module homomorphism `θ₀ : S →ₗ⁅K,S⁆ V k` (equivalently,
`V k` is isomorphic to a simple ideal of `S`). Using Weyl's complete reducibility theorem
(`TauCeti.exists_isCompl_of_isKilling`), Schur's lemma, and the pointwise `\eqref{derres}` formula
from `Structure.lean`, we show that every local derivation `Δ` on `SemiDirect K S (∀ k, V k)` with
`(Δ z).fst = 0` for all `z` is a global derivation.

All declarations in this module use only standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2202_00305.surjective_of_lieModuleHom_ne_zero`,
  `Papers.arxiv_2202_00305.range_eq_top_of_lieModuleHom_ne_zero`: any nonzero `S`-module
  homomorphism from `S` into an irreducible `S`-module `W` is surjective.
* `Papers.arxiv_2202_00305.exists_smul_of_lieModuleHom_adj`: any `S`-module homomorphism
  `θ : S →ₗ⁅K,S⁆ W` into a nontrivial finite-dimensional irreducible `S`-module is a scalar
  multiple of a fixed nonzero `θ₀ : S →ₗ⁅K,S⁆ W`.
* `Papers.arxiv_2202_00305.exists_lieModuleHom_pi_of_isLocalDerivation`,
  `Papers.arxiv_2202_00305.exists_lieModuleHom_pi_of_vanish_fst`: on `S × {0}`, a local
  derivation `Δ` acts on each summand `V q` by a single global `S`-module homomorphism `Θ q`.
* `Papers.arxiv_2202_00305.exists_lieModuleHom_block_of_exists_adj_hom`: for any block `(p, q)`
  where `V p` admits a nonzero `S →ₗ⁅K,S⁆ V p`, `v ↦ deltaProj Δ p q ⟨0, v⟩` is a single
  `S`-module homomorphism `V p →ₗ⁅K,S⁆ V q`.
* `Papers.arxiv_2202_00305.exists_derivation_of_isLocalDerivation_adjoint_case`: generalized
  Lemma 2.2 for finite families `V : κ → Type*` with `∀ k, ∃ θ₀, θ₀ ≠ 0`.
* `Papers.arxiv_2202_00305.exists_derivation_of_isLocalDerivation_iso_self`: exact statement of
  Lemma 2.2 assuming `∀ k, Nonempty (S ≃ₗ⁅K,S⁆ V k)`.

## Source correspondence

- `959-Kaygorodov_Kudaybergenov_Yuldashev.tex`, lines 233–325
  (Lemma 2.2, ):
  - Equations `\eqref{xxx}` (lines 260–279): `exists_lieModuleHom_pi_of_vanish_fst`.
  - Equations `\eqref{ii}` and `\eqref{yyy}` (lines 280–320):
    `exists_lieModuleHom_block_of_exists_adj_hom`.
  - Lemma 2.2 (lines 238–242 & 321–324): `exists_derivation_of_isLocalDerivation_adjoint_case`,
    `exists_derivation_of_isLocalDerivation_iso_self`.
-/

public section

namespace Papers.arxiv_2202_00305

open RightLeibnizAlgebra LieAlgebra LieModule
open scoped Papers.arxiv_2202_00305

/-! ### Surjectivity and scalar multiplicity of adjoint morphisms -/

section AdjointMorphisms

private theorem surjective_lieModuleHom_of_ne_zero {K S M W : Type*} [CommRing K]
    [LieRing S]
    [AddCommGroup M] [Module K M] [LieRingModule S M]
    [AddCommGroup W] [Module K W] [LieRingModule S W]
    [LieModule.IsIrreducible K S W] {f : M →ₗ⁅K,S⁆ W} (hf : f ≠ 0) :
    Function.Surjective f := by
  rw [← LieModuleHom.range_eq_top]
  refine (IsSimpleOrder.eq_bot_or_eq_top f.range).resolve_left fun hbot ↦ hf ?_
  ext m
  have hmem : f m ∈ f.range := (LieModuleHom.mem_range f (f m)).mpr ⟨m, rfl⟩
  rw [hbot, LieSubmodule.mem_bot] at hmem
  exact hmem

/-- Any nonzero `S`-module homomorphism from `S` into an irreducible `S`-module `W` has range
equal to `⊤`. -/
theorem range_eq_top_of_lieModuleHom_ne_zero {K S W : Type*} [CommRing K]
    [LieRing S] [LieAlgebra K S]
    [AddCommGroup W] [Module K W] [LieRingModule S W]
    [LieModule.IsIrreducible K S W] {θ₀ : S →ₗ⁅K,S⁆ W} (hθ₀ : θ₀ ≠ 0) :
    θ₀.range = ⊤ :=
  (LieModuleHom.range_eq_top θ₀).mpr (surjective_lieModuleHom_of_ne_zero hθ₀)

/-- Any nonzero `S`-module homomorphism from `S` into an irreducible `S`-module `W` is
surjective. -/
theorem surjective_of_lieModuleHom_ne_zero {K S W : Type*} [CommRing K]
    [LieRing S] [LieAlgebra K S]
    [AddCommGroup W] [Module K W] [LieRingModule S W]
    [LieModule.IsIrreducible K S W] {θ₀ : S →ₗ⁅K,S⁆ W} (hθ₀ : θ₀ ≠ 0) :
    Function.Surjective θ₀ :=
  surjective_lieModuleHom_of_ne_zero hθ₀

private lemma ker_lie_mem_zero_of_isCompl {K S W : Type*} [CommRing K]
    [LieRing S] [LieAlgebra K S]
    [AddCommGroup W] [Module K W] [LieRingModule S W]
    [LieModule.IsIrreducible K S W]
    {θ₀ : S →ₗ⁅K,S⁆ W} (hθ₀ : θ₀ ≠ 0) {J : LieSubmodule K S S} (hcompl : IsCompl θ₀.ker J)
    {x : S} (hx : x ∈ θ₀.ker) (w : W) : ⁅x, w⁆ = 0 := by
  obtain ⟨s, rfl⟩ := surjective_of_lieModuleHom_ne_zero hθ₀ w
  have hs : s ∈ θ₀.ker ⊔ J := hcompl.sup_eq_top.symm ▸ LieSubmodule.mem_top s
  rw [LieSubmodule.mem_sup] at hs
  obtain ⟨s₁, hs₁, s₂, hs₂, rfl⟩ := hs
  rw [map_add, LieModuleHom.mem_ker.mp hs₁, zero_add, ← LieModuleHom.map_lie]
  have hmem₁ : ⁅x, s₂⁆ ∈ θ₀.ker := by
    rw [← lie_skew]
    exact θ₀.ker.neg_mem (θ₀.ker.lie_mem hx)
  have hmem₂ : ⁅x, s₂⁆ ∈ J := J.lie_mem hs₂
  have hbot : ⁅x, s₂⁆ ∈ θ₀.ker ⊓ J := ⟨hmem₁, hmem₂⟩
  rw [hcompl.inf_eq_bot, LieSubmodule.mem_bot] at hbot
  rw [hbot, map_zero]

private lemma ker_le_ker_of_lieModuleHom_adj {K S W : Type*} [CommRing K]
    [LieRing S] [LieAlgebra K S]
    [AddCommGroup W] [Module K W] [LieRingModule S W]
    [LieModule.IsIrreducible K S W] (hN : ¬ LieModule.IsTrivial S W)
    {θ₀ : S →ₗ⁅K,S⁆ W} (hθ₀ : θ₀ ≠ 0) {J : LieSubmodule K S S} (hcompl : IsCompl θ₀.ker J)
    (θ : S →ₗ⁅K,S⁆ W) :
    θ.comp θ₀.ker.incl = 0 := by
  by_contra hne
  have hsurj : Function.Surjective (θ.comp θ₀.ker.incl) :=
    surjective_lieModuleHom_of_ne_zero hne
  have hex : ∃ (x : S) (w : W), ⁅x, w⁆ ≠ 0 := by
    by_contra! htriv
    exact hN ⟨htriv⟩
  obtain ⟨x, w, hxw⟩ := hex
  have hx : x ∈ θ₀.ker ⊔ J := hcompl.sup_eq_top.symm ▸ LieSubmodule.mem_top x
  rw [LieSubmodule.mem_sup] at hx
  obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := hx
  rw [add_lie, ker_lie_mem_zero_of_isCompl hθ₀ hcompl hx₁ w, zero_add] at hxw
  obtain ⟨y, hy⟩ := hsurj w
  apply hxw
  rw [← hy, LieModuleHom.comp_apply, LieSubmodule.incl_apply, ← LieModuleHom.map_lie]
  have hmem₁ : ⁅x₂, (y : S)⁆ ∈ θ₀.ker := θ₀.ker.lie_mem y.2
  have hmem₂ : ⁅x₂, (y : S)⁆ ∈ J := by
    rw [← lie_skew]
    exact J.neg_mem (J.lie_mem hx₂)
  have hbot : ⁅x₂, (y : S)⁆ ∈ θ₀.ker ⊓ J := ⟨hmem₁, hmem₂⟩
  rw [hcompl.inf_eq_bot, LieSubmodule.mem_bot] at hbot
  rw [hbot, map_zero]

private noncomputable def equivOfIsComplKer {K S W : Type*} [CommRing K]
    [LieRing S] [LieAlgebra K S]
    [AddCommGroup W] [Module K W] [LieRingModule S W]
    [LieModule.IsIrreducible K S W]
    {θ₀ : S →ₗ⁅K,S⁆ W} (hθ₀ : θ₀ ≠ 0) {J : LieSubmodule K S S} (hcompl : IsCompl θ₀.ker J) :
    J ≃ₗ⁅K,S⁆ W :=
  TauCeti.LieModuleEquiv.ofBijective (θ₀.comp J.incl)
    ⟨by
      rw [← LieModuleHom.ker_eq_bot, LieSubmodule.eq_bot_iff]
      intro j hj
      rw [LieModuleHom.mem_ker, LieModuleHom.comp_apply, LieSubmodule.incl_apply,
        ← LieModuleHom.mem_ker] at hj
      have hbot : (j : S) ∈ θ₀.ker ⊓ J := ⟨hj, j.2⟩
      rw [hcompl.inf_eq_bot, LieSubmodule.mem_bot] at hbot
      exact Subtype.ext hbot,
     fun w ↦ by
      obtain ⟨s, rfl⟩ := surjective_of_lieModuleHom_ne_zero hθ₀ w
      have hs : s ∈ θ₀.ker ⊔ J := hcompl.sup_eq_top.symm ▸ LieSubmodule.mem_top s
      rw [LieSubmodule.mem_sup] at hs
      obtain ⟨s₁, hs₁, s₂, hs₂, rfl⟩ := hs
      refine ⟨⟨s₂, hs₂⟩, ?_⟩
      simp [LieModuleHom.mem_ker.mp hs₁]⟩

/-- For a finite-dimensional semisimple Lie algebra `S` over an algebraically closed field `K` of
characteristic zero and a nontrivial finite-dimensional irreducible `S`-module `W`, any two
`S`-module homomorphisms `θ₀, θ : S →ₗ⁅K,S⁆ W` with `θ₀ ≠ 0` satisfy `θ = c • θ₀` for some
scalar `c : K`. -/
theorem exists_smul_of_lieModuleHom_adj
    {K S W : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [LieRing S] [LieAlgebra K S] [FiniteDimensional K S] [LieAlgebra.IsSemisimple K S]
    [AddCommGroup W] [Module K W] [LieRingModule S W] [LieModule K S W]
    [FiniteDimensional K W] [LieModule.IsIrreducible K S W]
    (hN : ¬ LieModule.IsTrivial S W)
    {θ₀ : S →ₗ⁅K,S⁆ W} (hθ₀ : θ₀ ≠ 0) (θ : S →ₗ⁅K,S⁆ W) :
    ∃ c : K, θ = c • θ₀ := by
  have hS_kill : LieAlgebra.IsKilling K S := inferInstance
  obtain ⟨J, hcompl⟩ := TauCeti.exists_isCompl_of_isKilling (K := K) (L := S) θ₀.ker
  have hker : θ.comp θ₀.ker.incl = 0 :=
    ker_le_ker_of_lieModuleHom_adj hN hθ₀ hcompl θ
  let e : J ≃ₗ⁅K,S⁆ W := equivOfIsComplKer hθ₀ hcompl
  obtain ⟨c, hc⟩ := exists_scalar_of_lieModuleHom_of_isIrreducible
    (LieModuleEquiv.refl : W ≃ₗ⁅K,S⁆ W) ((θ.comp J.incl).comp (e.symm : W →ₗ⁅K,S⁆ J))
  refine ⟨c, LieModuleHom.ext fun x ↦ ?_⟩
  have hx : x ∈ θ₀.ker ⊔ J := hcompl.sup_eq_top.symm ▸ LieSubmodule.mem_top x
  rw [LieSubmodule.mem_sup] at hx
  obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := hx
  have h1 : θ x₁ = 0 := by
    have := congrArg (fun f : θ₀.ker →ₗ⁅K,S⁆ W ↦ f ⟨x₁, hx₁⟩) hker
    simpa [LieModuleHom.comp_apply] using this
  have h1' : θ₀ x₁ = 0 := LieModuleHom.mem_ker.mp hx₁
  have h2 : θ x₂ = c • θ₀ x₂ := by
    have he := hc (e ⟨x₂, hx₂⟩)
    have hsymm : e.symm (e ⟨x₂, hx₂⟩) = ⟨x₂, hx₂⟩ := e.symm_apply_apply ⟨x₂, hx₂⟩
    simp only [LieModuleHom.comp_apply, LieModuleEquiv.coe_toLieModuleHom,
      LieSubmodule.incl_apply, LieModuleEquiv.refl_apply, hsymm] at he
    have he_eq : e ⟨x₂, hx₂⟩ = θ₀ x₂ := TauCeti.LieModuleEquiv.ofBijective_apply _ _ _
    rwa [he_eq] at he
  simp [h1, h1', h2]

end AdjointMorphisms

/-! ### Adjoint cross-homomorphism on `S` (`\eqref{xxx}`) -/

section CrossTermOnS

private theorem exists_lieModuleHom_coord_of_isLocalDerivation
    {K S : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [LieRing S] [LieAlgebra K S] [FiniteDimensional K S] [LieAlgebra.IsSemisimple K S]
    {κ : Type*} [Finite κ] {V : κ → Type*}
    [∀ k, AddCommGroup (V k)] [∀ k, Module K (V k)]
    [∀ k, LieRingModule S (V k)] [∀ k, LieModule K S (V k)] [∀ k, FiniteDimensional K (V k)]
    (hIrr : ∀ k, LieModule.IsIrreducible K S (V k))
    (hNtriv : ∀ k, ¬ LieModule.IsTrivial S (V k))
    {Δ : SemiDirect K S (∀ k, V k) →ₗ[K] SemiDirect K S (∀ k, V k)}
    (hΔ : IsLocalDerivation K (SemiDirect K S (∀ k, V k)) Δ) (q : κ) :
    ∃ θq : S →ₗ⁅K,S⁆ V q, ∀ x : S, (Δ ⟨x, 0⟩).snd q = θq x := by
  let hV : LieModule.maxTrivSubmodule K S (∀ k, V k) = ⊥ :=
    maxTrivSubmodule_pi_eq_bot hIrr hNtriv
  let T : S →ₗ[K] V q :=
    { toFun := fun x ↦ (Δ ⟨x, 0⟩).snd q
      map_add' := fun x y ↦ by
        have hadd : (⟨x + y, 0⟩ : SemiDirect K S (∀ k, V k)) = ⟨x, 0⟩ + ⟨y, 0⟩ := by
          ext <;> simp
        change (Δ ⟨x + y, 0⟩).snd q = (Δ ⟨x, 0⟩).snd q + (Δ ⟨y, 0⟩).snd q
        rw [hadd, map_add, SemiDirect.add_snd, Pi.add_apply]
      map_smul' := fun r x ↦ by
        have hsmul : (⟨r • x, 0⟩ : SemiDirect K S (∀ k, V k)) = r • ⟨x, 0⟩ := by
          ext <;> simp
        change (Δ ⟨r • x, 0⟩).snd q = r • (Δ ⟨x, 0⟩).snd q
        rw [hsmul, map_smul, SemiDirect.smul_snd, Pi.smul_apply] }
  have hpoint : ∀ x : S, ∃ θ : S →ₗ⁅K,S⁆ V q, T x = θ x := fun x ↦ by
    obtain ⟨D, hD⟩ := hΔ ⟨x, 0⟩
    obtain ⟨a, θ', π', hDa⟩ := derivation_eq_rightMul_add_of_isSemisimple_pi hV D
    obtain ⟨_, hsnd⟩ := hDa x 0 q
    have hDsnd := congrArg (fun u : SemiDirect K S (∀ k, V k) ↦ u.snd q) hD
    refine ⟨θ' q, ?_⟩
    change (Δ ⟨x, 0⟩).snd q = θ' q x
    rw [hDsnd, hsnd]
    simp
  by_cases hex : ∃ θ₀ : S →ₗ⁅K,S⁆ V q, θ₀ ≠ 0
  · obtain ⟨θ₀, hθ₀⟩ := hex
    have hpt_smul : ∀ x : S, ∃ c : K, T x = c • (θ₀ : S →ₗ[K] V q) x := fun x ↦ by
      obtain ⟨θ, hθ⟩ := hpoint x
      obtain ⟨c, rfl⟩ := exists_smul_of_lieModuleHom_adj (hNtriv q) hθ₀ θ
      exact ⟨c, hθ⟩
    obtain ⟨c, hc⟩ := exists_eq_smul_of_forall_exists_apply_eq_smul T (θ₀ : S →ₗ[K] V q) hpt_smul
    refine ⟨c • θ₀, fun x ↦ ?_⟩
    have hx := LinearMap.congr_fun hc x
    simpa [T] using hx
  · refine ⟨0, fun x ↦ ?_⟩
    obtain ⟨θ, hθ⟩ := hpoint x
    have hθ0 : θ = 0 := by
      by_contra hne
      exact hex ⟨θ, hne⟩
    change T x = (0 : S →ₗ⁅K,S⁆ V q) x
    rw [hθ, hθ0, zero_apply]

/-- For a local derivation `Δ` on `SemiDirect K S (∀ k, V k)` where each `V k` is a nontrivial
finite-dimensional irreducible `S`-module, there exists a family `Θ : ∀ k, S →ₗ⁅K,S⁆ V k` such
that `(Δ ⟨x, 0⟩).snd q = Θ q x` for all `x : S` and `q : κ`. -/
theorem exists_lieModuleHom_pi_of_isLocalDerivation
    {K S : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [LieRing S] [LieAlgebra K S] [FiniteDimensional K S] [LieAlgebra.IsSemisimple K S]
    {κ : Type*} [Finite κ] {V : κ → Type*}
    [∀ k, AddCommGroup (V k)] [∀ k, Module K (V k)]
    [∀ k, LieRingModule S (V k)] [∀ k, LieModule K S (V k)] [∀ k, FiniteDimensional K (V k)]
    (hIrr : ∀ k, LieModule.IsIrreducible K S (V k))
    (hNtriv : ∀ k, ¬ LieModule.IsTrivial S (V k))
    {Δ : SemiDirect K S (∀ k, V k) →ₗ[K] SemiDirect K S (∀ k, V k)}
    (hΔ : IsLocalDerivation K (SemiDirect K S (∀ k, V k)) Δ) :
    ∃ Θ : ∀ k, S →ₗ⁅K,S⁆ V k, ∀ (x : S) (q : κ), (Δ ⟨x, 0⟩).snd q = Θ q x := by
  classical
  have hcoord : ∀ q : κ, ∃ θq : S →ₗ⁅K,S⁆ V q, ∀ x : S, (Δ ⟨x, 0⟩).snd q = θq x :=
    fun q ↦ exists_lieModuleHom_coord_of_isLocalDerivation hIrr hNtriv hΔ q
  choose Θ hΘ using hcoord
  exact ⟨Θ, fun x q ↦ hΘ q x⟩

/-- If `Δ` is a local derivation on `SemiDirect K S (∀ k, V k)` satisfying `(Δ z).fst = 0` for
all `z`, then there exists `Θ : ∀ k, S →ₗ⁅K,S⁆ V k` such that
`Δ ⟨x, 0⟩ = ⟨0, fun q ↦ Θ q x⟩` for all `x : S`. -/
theorem exists_lieModuleHom_pi_of_vanish_fst
    {K S : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [LieRing S] [LieAlgebra K S] [FiniteDimensional K S] [LieAlgebra.IsSemisimple K S]
    {κ : Type*} [Finite κ] {V : κ → Type*}
    [∀ k, AddCommGroup (V k)] [∀ k, Module K (V k)]
    [∀ k, LieRingModule S (V k)] [∀ k, LieModule K S (V k)] [∀ k, FiniteDimensional K (V k)]
    (hIrr : ∀ k, LieModule.IsIrreducible K S (V k))
    (hNtriv : ∀ k, ¬ LieModule.IsTrivial S (V k))
    {Δ : SemiDirect K S (∀ k, V k) →ₗ[K] SemiDirect K S (∀ k, V k)}
    (hΔ : IsLocalDerivation K (SemiDirect K S (∀ k, V k)) Δ)
    (hfst : ∀ z, (Δ z).fst = 0) :
    ∃ Θ : ∀ k, S →ₗ⁅K,S⁆ V k, ∀ x : S, Δ ⟨x, 0⟩ = ⟨0, fun q ↦ Θ q x⟩ := by
  obtain ⟨Θ, hΘ⟩ := exists_lieModuleHom_pi_of_isLocalDerivation hIrr hNtriv hΔ
  refine ⟨Θ, fun x ↦ ?_⟩
  ext q
  · exact hfst ⟨x, 0⟩
  · exact hΘ x q

end CrossTermOnS

/-! ### Block projections `\Delta_{p,q}` on `V p` (`\eqref{ii}`, `\eqref{yyy}`) -/

section BlockProjectionReduction

private theorem deltaProj_eq_zero_of_isEmpty_equiv
    {K S : Type*} [Field K] [CharZero K]
    [LieRing S] [LieAlgebra K S] [FiniteDimensional K S] [LieAlgebra.IsSemisimple K S]
    {κ : Type*} [Finite κ] [DecidableEq κ] {V : κ → Type*}
    [∀ k, AddCommGroup (V k)] [∀ k, Module K (V k)]
    [∀ k, LieRingModule S (V k)] [∀ k, LieModule K S (V k)] [∀ k, FiniteDimensional K (V k)]
    (hIrr : ∀ k, LieModule.IsIrreducible K S (V k))
    (hNtriv : ∀ k, ¬ LieModule.IsTrivial S (V k))
    {Δ : SemiDirect K S (∀ k, V k) →ₗ[K] SemiDirect K S (∀ k, V k)}
    (hΔ : IsLocalDerivation K (SemiDirect K S (∀ k, V k)) Δ)
    {p q : κ} (hempty : IsEmpty (V p ≃ₗ⁅K,S⁆ V q)) (v : V p) :
    deltaProj Δ p q ⟨0, v⟩ = 0 := by
  have hpq : p ≠ q := by
    rintro rfl
    exact hempty.false LieModuleEquiv.refl
  have hV : LieModule.maxTrivSubmodule K S (∀ k, V k) = ⊥ :=
    maxTrivSubmodule_pi_eq_bot hIrr hNtriv
  obtain ⟨a, θ, π, _, hproj⟩ := deltaProj_eq_of_local_pointwise hV hΔ p q 0 v
  have hπ : π = 0 := lieModuleHom_eq_zero_of_isEmpty_equiv hempty π
  rw [hproj, hπ]
  simp [hpq]

private theorem deltaProj_apply_theta_eq_smul
    {K S : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [LieRing S] [LieAlgebra K S] [FiniteDimensional K S] [LieAlgebra.IsSemisimple K S]
    {κ : Type*} [Finite κ] [DecidableEq κ] {V : κ → Type*}
    [∀ k, AddCommGroup (V k)] [∀ k, Module K (V k)]
    [∀ k, LieRingModule S (V k)] [∀ k, LieModule K S (V k)] [∀ k, FiniteDimensional K (V k)]
    (hIrr : ∀ k, LieModule.IsIrreducible K S (V k))
    (hNtriv : ∀ k, ¬ LieModule.IsTrivial S (V k))
    {Δ : SemiDirect K S (∀ k, V k) →ₗ[K] SemiDirect K S (∀ k, V k)}
    (hΔ : IsLocalDerivation K (SemiDirect K S (∀ k, V k)) Δ)
    (hfst : ∀ z, (Δ z).fst = 0)
    {p q : κ} (e : V p ≃ₗ⁅K,S⁆ V q)
    {θ₀ : S →ₗ⁅K,S⁆ V p} (hθ₀ : θ₀ ≠ 0)
    (Θ : ∀ k, S →ₗ⁅K,S⁆ V k) (hΘ : ∀ x : S, Δ ⟨x, 0⟩ = ⟨0, fun k ↦ Θ k x⟩)
    (x : S) :
    ∃ c : K, deltaProj Δ p q ⟨0, θ₀ x⟩ = c • e (θ₀ x) := by
  have hV : LieModule.maxTrivSubmodule K S (∀ k, V k) = ⊥ :=
    maxTrivSubmodule_pi_eq_bot hIrr hNtriv
  let θ₁ : S →ₗ⁅K,S⁆ V q := (e : V p →ₗ⁅K,S⁆ V q).comp θ₀
  have hθ₁ : θ₁ ≠ 0 := by
    intro hzero
    apply hθ₀
    ext s
    have hs : e (θ₀ s) = 0 := by
      simpa [θ₁] using congrArg (fun f : S →ₗ⁅K,S⁆ V q ↦ f s) hzero
    exact e.injective (by simpa using hs)
  obtain ⟨c₀, hc₀⟩ := exists_smul_of_lieModuleHom_adj (hNtriv q) hθ₁ (Θ q)
  obtain ⟨a, θ, π, hxa, hproj⟩ := deltaProj_eq_of_local_pointwise hV hΔ p q x (θ₀ x)
  rw [hfst ⟨x, Pi.single p (θ₀ x)⟩] at hxa
  have hact : -⁅a, θ₀ x⁆ = 0 := by
    have hcomm : ⁅a, θ₀ x⁆ = 0 := by
      rw [← LieModuleHom.map_lie, ← lie_skew a x, ← hxa, neg_zero, map_zero]
    rw [hcomm, neg_zero]
  have hite : (if h : p = q then h ▸ (-⁅a, θ₀ x⁆) else 0) = 0 := by
    split_ifs with hpq
    · subst hpq; exact hact
    · rfl
  obtain ⟨c₁, hc₁⟩ := exists_smul_of_lieModuleHom_adj (hNtriv q) hθ₁ θ
  obtain ⟨c₂, hc₂⟩ := exists_scalar_of_lieModuleHom_of_isIrreducible e π
  have hsplit : (⟨0, θ₀ x⟩ : SemiDirect K S (V p)) = ⟨x, θ₀ x⟩ - ⟨x, 0⟩ := by
    ext <;> simp
  have hzero_x : deltaProj Δ p q ⟨x, 0⟩ = c₀ • e (θ₀ x) := by
    rw [deltaProj_apply]
    have hpi : (Pi.single p (0 : V p) : ∀ k, V k) = 0 := Pi.single_zero p
    rw [hpi, hΘ x]
    change Θ q x = c₀ • e (θ₀ x)
    rw [hc₀]
    rfl
  refine ⟨c₁ + c₂ - c₀, ?_⟩
  rw [hsplit, map_sub, hproj, hite, zero_add, hc₁, hc₂ (θ₀ x), hzero_x]
  change c₁ • e (θ₀ x) + c₂ • e (θ₀ x) - c₀ • e (θ₀ x) = (c₁ + c₂ - c₀) • e (θ₀ x)
  rw [sub_smul, add_smul]

/-- For a local derivation `Δ` on `SemiDirect K S (∀ k, V k)` with `∀ z, (Δ z).fst = 0`, if
the summand `V p` admits a nonzero `S`-module homomorphism `θ₀ : S →ₗ⁅K,S⁆ V p`, then the block
restriction `v ↦ deltaProj Δ p q ⟨0, v⟩` is a single `S`-module homomorphism `V p →ₗ⁅K,S⁆ V q`. -/
theorem exists_lieModuleHom_block_of_exists_adj_hom
    {K S : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [LieRing S] [LieAlgebra K S] [FiniteDimensional K S] [LieAlgebra.IsSemisimple K S]
    {κ : Type*} [Finite κ] [DecidableEq κ] {V : κ → Type*}
    [∀ k, AddCommGroup (V k)] [∀ k, Module K (V k)]
    [∀ k, LieRingModule S (V k)] [∀ k, LieModule K S (V k)] [∀ k, FiniteDimensional K (V k)]
    (hIrr : ∀ k, LieModule.IsIrreducible K S (V k))
    (hNtriv : ∀ k, ¬ LieModule.IsTrivial S (V k))
    {Δ : SemiDirect K S (∀ k, V k) →ₗ[K] SemiDirect K S (∀ k, V k)}
    (hΔ : IsLocalDerivation K (SemiDirect K S (∀ k, V k)) Δ)
    (hfst : ∀ z, (Δ z).fst = 0)
    (p q : κ) {θ₀ : S →ₗ⁅K,S⁆ V p} (hθ₀ : θ₀ ≠ 0) :
    ∃ π : V p →ₗ⁅K,S⁆ V q, ∀ v : V p, deltaProj Δ p q ⟨0, v⟩ = π v := by
  by_cases hne : Nonempty (V p ≃ₗ⁅K,S⁆ V q)
  · obtain ⟨e⟩ := hne
    obtain ⟨Θ, hΘ⟩ := exists_lieModuleHom_pi_of_vanish_fst hIrr hNtriv hΔ hfst
    let T : V p →ₗ[K] V q := (deltaProj Δ p q).comp (SemiDirect.inr K S (V p))
    have hpt : ∀ v : V p, ∃ c : K, T v = c • (e : V p →ₗ[K] V q) v := fun v ↦ by
      obtain ⟨x, rfl⟩ := surjective_of_lieModuleHom_ne_zero hθ₀ v
      exact deltaProj_apply_theta_eq_smul hIrr hNtriv hΔ hfst e hθ₀ Θ hΘ x
    obtain ⟨c, hc⟩ := exists_eq_smul_of_forall_exists_apply_eq_smul T (e : V p →ₗ[K] V q) hpt
    refine ⟨c • (e : V p →ₗ⁅K,S⁆ V q), fun v ↦ ?_⟩
    have hv := LinearMap.congr_fun hc v
    simpa [T] using hv
  · rw [not_nonempty_iff] at hne
    exact ⟨0, fun v ↦ deltaProj_eq_zero_of_isEmpty_equiv hIrr hNtriv hΔ hne v⟩

end BlockProjectionReduction

/-! ### Lemma 2.2: adjoint case and isomorphic-to-`S` case -/

section LemmaAdjointCase

private noncomputable def lieModuleHomPiOfCoords
    {K S κ : Type*} [Field K] [LieRing S] [LieAlgebra K S] {V : κ → Type*}
    [∀ k, AddCommGroup (V k)] [∀ k, Module K (V k)]
    [∀ k, LieRingModule S (V k)]
    (Θ : ∀ k, S →ₗ⁅K,S⁆ V k) :
    S →ₗ⁅K,S⁆ (∀ k, V k) where
  toFun x q := Θ q x
  map_add' x y := funext fun q ↦ (Θ q).map_add x y
  map_smul' r x := funext fun q ↦ (Θ q).map_smul r x
  map_lie' {x y} := funext fun q ↦ (Θ q).map_lie x y

private noncomputable def lieModuleHomEndOfBlocks
    {K S κ : Type*} [Field K] [Fintype κ] [LieRing S] {V : κ → Type*}
    [∀ k, AddCommGroup (V k)] [∀ k, Module K (V k)]
    [∀ k, LieRingModule S (V k)]
    (P_blk : ∀ p q : κ, V p →ₗ⁅K,S⁆ V q) :
    (∀ k, V k) →ₗ⁅K,S⁆ (∀ k, V k) where
  toFun v q := ∑ p : κ, P_blk p q (v p)
  map_add' v w := funext fun q ↦ by
    simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' r v := funext fun q ↦ by
    simp only [Pi.smul_apply, RingHom.id_apply, map_smul, Finset.smul_sum]
  map_lie' {x v} := funext fun q ↦ by
    simp only [pi_lie_apply, LieModuleHom.map_lie, lie_sum]

/-- Let `S` be a finite-dimensional semisimple Lie algebra over an algebraically closed field `K`
of characteristic zero, and let `V : κ → Type*` be a finite family of nontrivial finite-dimensional
irreducible `S`-modules each admitting a nonzero `S`-module homomorphism `S →ₗ⁅K,S⁆ V k`. Then
every local derivation `Δ` on `SemiDirect K S (∀ k, V k)` satisfying `(Δ z).fst = 0` for all `z`
is a global derivation. -/
theorem exists_derivation_of_isLocalDerivation_adjoint_case
    {K S : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [LieRing S] [LieAlgebra K S] [FiniteDimensional K S] [LieAlgebra.IsSemisimple K S]
    {κ : Type*} [Finite κ] {V : κ → Type*}
    [∀ k, AddCommGroup (V k)] [∀ k, Module K (V k)]
    [∀ k, LieRingModule S (V k)] [∀ k, LieModule K S (V k)] [∀ k, FiniteDimensional K (V k)]
    (hIrr : ∀ k, LieModule.IsIrreducible K S (V k))
    (hNtriv : ∀ k, ¬ LieModule.IsTrivial S (V k))
    (hadj : ∀ k, ∃ θ₀ : S →ₗ⁅K,S⁆ V k, θ₀ ≠ 0)
    {Δ : SemiDirect K S (∀ k, V k) →ₗ[K] SemiDirect K S (∀ k, V k)}
    (hΔ : IsLocalDerivation K (SemiDirect K S (∀ k, V k)) Δ)
    (hfst : ∀ z, (Δ z).fst = 0) :
    ∃ D : RightLeibnizDerivation K (SemiDirect K S (∀ k, V k)),
      (D : SemiDirect K S (∀ k, V k) →ₗ[K] SemiDirect K S (∀ k, V k)) = Δ := by
  classical
  let instFintype : Fintype κ := Fintype.ofFinite κ
  obtain ⟨Θ, hΘ⟩ := exists_lieModuleHom_pi_of_vanish_fst hIrr hNtriv hΔ hfst
  have hblk : ∀ p q : κ, ∃ π : V p →ₗ⁅K,S⁆ V q, ∀ v : V p, deltaProj Δ p q ⟨0, v⟩ = π v := by
    intro p q
    obtain ⟨θ₀, hθ₀⟩ := hadj p
    exact exists_lieModuleHom_block_of_exists_adj_hom hIrr hNtriv hΔ hfst p q hθ₀
  choose P_blk hP_blk using hblk
  let θ : S →ₗ⁅K,S⁆ (∀ k, V k) := lieModuleHomPiOfCoords Θ
  let π : (∀ k, V k) →ₗ⁅K,S⁆ (∀ k, V k) := lieModuleHomEndOfBlocks P_blk
  refine ⟨semiDirectDerivOfParts 0 θ π, LinearMap.ext fun z ↦ ?_⟩
  ext q
  · change (semiDirectDerivOfParts 0 θ π z).fst = (Δ z).fst
    rw [semiDirectDerivOfParts_fst, lie_zero, hfst z]
  · change (semiDirectDerivOfParts 0 θ π z).snd q = (Δ z).snd q
    rw [semiDirectDerivOfParts_snd, Pi.add_apply, Pi.add_apply, Pi.neg_apply, zero_lie,
      Pi.zero_apply, neg_zero, zero_add]
    have hz_split : z = ⟨z.fst, 0⟩ + SemiDirect.inr K S (∀ k, V k) z.snd := by
      ext <;> simp
    have hsnd_sum : z.snd = ∑ p : κ, Pi.single p (z.snd p) := (Finset.univ_sum_single z.snd).symm
    have hΔ_snd : Δ (SemiDirect.inr K S (∀ k, V k) z.snd) =
        ∑ p : κ, Δ ⟨0, Pi.single p (z.snd p)⟩ := by
      conv_lhs => rw [hsnd_sum, map_sum, map_sum]
      rfl
    have hsum_snd : (∑ p : κ, Δ ⟨0, Pi.single p (z.snd p)⟩).snd =
        ∑ p : κ, (Δ ⟨0, Pi.single p (z.snd p)⟩).snd :=
      map_sum (SemiDirect.sndLinear K S (∀ k, V k))
        (fun p ↦ Δ ⟨0, Pi.single p (z.snd p)⟩) Finset.univ
    conv_rhs => rw [hz_split, map_add, SemiDirect.add_snd, Pi.add_apply, hΘ z.fst, hΔ_snd,
      hsum_snd]
    change Θ q z.fst + ∑ p : κ, P_blk p q (z.snd p) =
      Θ q z.fst + (∑ p : κ, (Δ ⟨0, Pi.single p (z.snd p)⟩).snd) q
    congr 1
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    exact (hP_blk p q (z.snd p)).symm

/-- If `S` is a finite-dimensional semisimple Lie algebra over an algebraically closed field `K` of
characteristic zero and each irreducible summand `V k` is isomorphic to `S` as an `S`-module, then
every local derivation `Δ` on `SemiDirect K S (∀ k, V k)` mapping into the Leibniz kernel
(`∀ z, (Δ z).fst = 0`) is a global derivation. -/
theorem exists_derivation_of_isLocalDerivation_iso_self
    {K S : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [LieRing S] [LieAlgebra K S] [FiniteDimensional K S] [LieAlgebra.IsSemisimple K S]
    {κ : Type*} [Finite κ] {V : κ → Type*}
    [∀ k, AddCommGroup (V k)] [∀ k, Module K (V k)]
    [∀ k, LieRingModule S (V k)] [∀ k, LieModule K S (V k)] [∀ k, FiniteDimensional K (V k)]
    (hIrr : ∀ k, LieModule.IsIrreducible K S (V k))
    (hNtriv : ∀ k, ¬ LieModule.IsTrivial S (V k))
    (hIso : ∀ k, Nonempty (S ≃ₗ⁅K,S⁆ V k))
    {Δ : SemiDirect K S (∀ k, V k) →ₗ[K] SemiDirect K S (∀ k, V k)}
    (hΔ : IsLocalDerivation K (SemiDirect K S (∀ k, V k)) Δ)
    (hfst : ∀ z, (Δ z).fst = 0) :
    ∃ D : RightLeibnizDerivation K (SemiDirect K S (∀ k, V k)),
      (D : SemiDirect K S (∀ k, V k) →ₗ[K] SemiDirect K S (∀ k, V k)) = Δ := by
  have hadj : ∀ k, ∃ θ₀ : S →ₗ⁅K,S⁆ V k, θ₀ ≠ 0 := fun k ↦ by
    obtain ⟨e⟩ := hIso k
    have instNt : Nontrivial (V k) :=
      @LieModule.nontrivial_of_isIrreducible K S (V k) _ _ _ _ _ (hIrr k)
    obtain ⟨v, hv⟩ := exists_ne (0 : V k)
    refine ⟨(e : S →ₗ⁅K,S⁆ V k), fun hzero ↦ hv ?_⟩
    have h0 := congrArg (fun f : S →ₗ⁅K,S⁆ V k ↦ f (e.symm v)) hzero
    simpa using h0
  exact exists_derivation_of_isLocalDerivation_adjoint_case hIrr hNtriv hadj hΔ hfst

end LemmaAdjointCase

end Papers.arxiv_2202_00305
