module

public import Papers.arxiv_2202_00305.Structure
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import Papers.arxiv_2202_00305.Sl2Lowering
import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Algebra.Lie.CartanExists
import Mathlib.LinearAlgebra.RootSystem.BaseExists
import TauCeti.Algebra.Lie.HighestWeight.Existence
import TauCeti.Algebra.Lie.HighestWeight.Module
import TauCeti.Algebra.Lie.Schur
import TauCeti.Algebra.Lie.Weights.Borel
import TauCeti.Algebra.Lie.Weights.Central
import TauCeti.Algebra.Lie.Weights.Diagonalizable

/-!
# Local Derivations in the Non-Adjoint Case (Lemma 2.3)

This module formalizes Lemma 2.3 of Ivan Kaygorodov, Karimbergen Kudaybergenov,
and Inomjon Yuldashev, *Local derivations of semisimple Leibniz algebras* (`arXiv:2202.00305v1`),
for finite families `V : κ → Type*` of nontrivial irreducible modules over a finite-dimensional
semisimple Lie algebra `S` over an algebraically closed characteristic-zero field `K`:

- Off-diagonal blocks `deltaProj Δ p q ⟨0, v⟩` (`p ≠ q`) match equivariant maps `V p →ₗ⁅K,S⁆ V q`.
- Diagonal blocks `deltaProj Δ p p ⟨0, v⟩` are scalar multiples of the identity when `Δ` lands in
  the module part and no nonzero `S`-homomorphism `S →ₗ⁅K,S⁆ V p` exists (`Subsingleton`).
  Here Case 1 (non-root weight differences) and Case 2 (root-step lowering via
  `exists_sl2_lowering_pair` from `Sl2Lowering.lean`) are proved in full generality without
  assuming unit weight multiplicity.
- Combining all blocks yields the global right Leibniz derivation for any local derivation
  satisfying `∀ z, (Δ z).fst = 0` and `∀ k, Subsingleton (S →ₗ⁅K,S⁆ V k)` (and in particular for
  simple `S` when no `V k` is isomorphic to `S` as an `S`-module).

All declarations in this module use only standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2202_00305.exists_lieModuleHom_offdiag`: off-diagonal block equivariance.
* `Papers.arxiv_2202_00305.exists_scalar_diag_of_vanish_fst_zero_inl`: diagonal scalarity on
  each irreducible summand `V p`.
* `Papers.arxiv_2202_00305.exists_derivation_of_isLocalDerivation_nonAdjoint_case`: full
  Lemma 2.3 for semisimple `S` with `∀ k, Subsingleton (S →ₗ⁅K,S⁆ V k)`.
* `Papers.arxiv_2202_00305.exists_derivation_of_isLocalDerivation_not_iso_self`: exact paper
  statement of Lemma 2.3 for simple `S` and `∀ k, IsEmpty (S ≃ₗ⁅K,S⁆ V k)`.

## Source correspondence

- `959-Kaygorodov_Kudaybergenov_Yuldashev.tex`, lines 328–537: `exists_lieModuleHom_offdiag`,
  `exists_scalar_diag_of_vanish_fst_zero_inl`,
  `exists_derivation_of_isLocalDerivation_nonAdjoint_case`,
  `exists_derivation_of_isLocalDerivation_not_iso_self`.
-/

public section

namespace Papers.arxiv_2202_00305

open RightLeibnizAlgebra LieAlgebra LieModule TauCeti
open scoped Papers.arxiv_2202_00305

/-! ### Off-diagonal blocks (`p ≠ q`) -/

section OffDiagonal

private def deltaProjZero {K S : Type*} [Field K] [AddCommGroup S] [Module K S]
    {κ : Type*} [DecidableEq κ] {V : κ → Type*}
    [∀ k, AddCommGroup (V k)] [∀ k, Module K (V k)]
    (Δ : SemiDirect K S (∀ k, V k) →ₗ[K] SemiDirect K S (∀ k, V k)) (p q : κ) :
    V p →ₗ[K] V q where
  toFun v := deltaProj Δ p q ⟨0, v⟩
  map_add' u v := by
    have hadd : (⟨0, u + v⟩ : SemiDirect K S (V p)) = ⟨0, u⟩ + ⟨0, v⟩ := by ext <;> simp
    change deltaProj Δ p q ⟨0, u + v⟩ = deltaProj Δ p q ⟨0, u⟩ + deltaProj Δ p q ⟨0, v⟩
    rw [hadd, map_add]
  map_smul' r v := by
    have hsmul : (⟨0, r • v⟩ : SemiDirect K S (V p)) = r • ⟨0, v⟩ := by ext <;> simp
    change deltaProj Δ p q ⟨0, r • v⟩ = r • deltaProj Δ p q ⟨0, v⟩
    rw [hsmul, map_smul]

/-- Every local derivation `Δ` on `SemiDirect K S (∀ k, V k)` acts on each off-diagonal block
`deltaProj Δ p q ⟨0, _⟩` (`p ≠ q`) as an `S`-module homomorphism `V p →ₗ⁅K,S⁆ V q`. -/
theorem exists_lieModuleHom_offdiag
    {K S : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [LieRing S] [LieAlgebra K S] [FiniteDimensional K S] [LieAlgebra.IsSemisimple K S]
    {κ : Type*} [Finite κ] [DecidableEq κ] {V : κ → Type*}
    [∀ k, AddCommGroup (V k)] [∀ k, Module K (V k)]
    [∀ k, LieRingModule S (V k)] [∀ k, LieModule K S (V k)] [∀ k, FiniteDimensional K (V k)]
    (hIrr : ∀ k, LieModule.IsIrreducible K S (V k))
    (hNtriv : ∀ k, ¬ LieModule.IsTrivial S (V k))
    {Δ : SemiDirect K S (∀ k, V k) →ₗ[K] SemiDirect K S (∀ k, V k)}
    (hΔ : IsLocalDerivation K (SemiDirect K S (∀ k, V k)) Δ)
    {p q : κ} (hpq : p ≠ q) :
    ∃ π : V p →ₗ⁅K,S⁆ V q, ∀ v : V p, deltaProj Δ p q ⟨0, v⟩ = π v := by
  let _ := hIrr p
  let _ := hIrr q
  have hV : LieModule.maxTrivSubmodule K S (∀ k, V k) = ⊥ :=
    maxTrivSubmodule_pi_eq_bot hIrr hNtriv
  have hpt : ∀ v : V p, ∃ π' : V p →ₗ⁅K,S⁆ V q, deltaProj Δ p q ⟨0, v⟩ = π' v := by
    intro v
    obtain ⟨_, θ, π', _, hdp⟩ := deltaProj_eq_of_local_pointwise hV hΔ p q 0 v
    refine ⟨π', ?_⟩
    rw [hdp]
    simp [hpq]
  by_cases heq : Nonempty (V p ≃ₗ⁅K,S⁆ V q)
  · obtain ⟨e⟩ := heq
    let T := deltaProjZero Δ p q
    have hscal : ∀ v : V p, ∃ c : K, T v = c • (e : V p →ₗ[K] V q) v := by
      intro v
      obtain ⟨π', hπ'⟩ := hpt v
      obtain ⟨c, hc⟩ := exists_scalar_of_lieModuleHom_of_isIrreducible e π'
      exact ⟨c, hπ'.trans (hc v)⟩
    obtain ⟨c, hc⟩ := exists_eq_smul_of_forall_exists_apply_eq_smul T (e : V p →ₗ[K] V q) hscal
    let π : V p →ₗ⁅K,S⁆ V q :=
      { toLinearMap := c • (e : V p →ₗ[K] V q)
        map_lie' := fun {s v} ↦ by
          change c • (e : V p →ₗ⁅K,S⁆ V q) ⁅s, v⁆ = ⁅s, c • (e : V p →ₗ⁅K,S⁆ V q) v⁆
          rw [LieModuleHom.map_lie, lie_smul] }
    refine ⟨π, fun v ↦ ?_⟩
    change T v = (c • (e : V p →ₗ[K] V q)) v
    rw [hc]
  · refine ⟨0, fun v ↦ ?_⟩
    obtain ⟨π', hπ'⟩ := hpt v
    rw [hπ', lieModuleHom_eq_zero_of_isEmpty_equiv (not_nonempty_iff.mp heq) π']

end OffDiagonal

/-! ### Diagonal weight-space scalarity, Case 1, and Case 2 -/

section WeightSpaceScalars

private lemma smul_eq_smul_of_ne_zero
    {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    {a b : K} {v : M} (hv : v ≠ 0) (h : a • v = b • v) : a = b :=
  sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, h, sub_self])).resolve_right hv)

private lemma exists_weightSpace_scalar
    {K S : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [LieRing S] [LieAlgebra K S] [FiniteDimensional K S] [LieAlgebra.IsSemisimple K S]
    {κ : Type*} [Finite κ] [DecidableEq κ] {V : κ → Type*}
    [∀ k, AddCommGroup (V k)] [∀ k, Module K (V k)]
    [∀ k, LieRingModule S (V k)] [∀ k, LieModule K S (V k)] [∀ k, FiniteDimensional K (V k)]
    (hIrr : ∀ k, LieModule.IsIrreducible K S (V k))
    (hNtriv : ∀ k, ¬ LieModule.IsTrivial S (V k))
    (H : LieSubalgebra K S) [H.IsCartanSubalgebra]
    (e : Weight K H S → S) (he : IsSl2System e)
    (h₀ : H) (hh₀ : ∀ α ∈ H.root, (α : H → K) h₀ ≠ 0)
    {Δ : SemiDirect K S (∀ k, V k) →ₗ[K] SemiDirect K S (∀ k, V k)}
    (hΔ : IsLocalDerivation K (SemiDirect K S (∀ k, V k)) Δ)
    (hfst : ∀ z, (Δ z).fst = 0) (hinl : ∀ x : S, Δ ⟨x, 0⟩ = 0)
    {p : κ} (hθ : Subsingleton (S →ₗ⁅K,S⁆ V p)) (χ : Weight K H (V p)) :
    ∃ c : K, ∀ v ∈ LieModule.weightSpace (V p) (χ : H → K),
      deltaProj Δ p p ⟨0, v⟩ = c • v := by
  let _ := hIrr p
  have hV : LieModule.maxTrivSubmodule K S (∀ k, V k) = ⊥ :=
    maxTrivSubmodule_pi_eq_bot hIrr hNtriv
  let W := (LieModule.weightSpace (V p) (χ : H → K)).toSubmodule
  let T : W →ₗ[K] V p := (deltaProjZero Δ p p).comp W.subtype
  have hpt : ∀ u : W, ∃ c : K, T u = c • (u : V p) := by
    intro u
    obtain ⟨a, θ, π, hfa, hdp⟩ := deltaProj_eq_of_local_pointwise hV hΔ p p (h₀ : S) (u : V p)
    have hha : ⁅(h₀ : S), a⁆ = 0 := hfa.symm.trans (hfst ⟨(h₀ : S), Pi.single p (u : V p)⟩)
    have haH : a ∈ H := mem_cartan_of_bracket_regular_eq_zero H e he h₀ hh₀ hha
    have hθ0 : θ = 0 := Subsingleton.elim θ 0
    obtain ⟨d, hd⟩ := TauCeti.exists_forall_apply_eq_smul (K := K) (L := S) (M := V p) π
    have hact : ⁅a, (u : V p)⁆ = χ ⟨a, haH⟩ • (u : V p) :=
      TauCeti.mem_genWeightSpace_iff_forall_lie_eq_smul.mp
        (weightSpace_le_genWeightSpace (V p) (χ : H → K) u.2) ⟨a, haH⟩
    have heq_in : deltaProj Δ p p ⟨(h₀ : S), (u : V p)⟩ = T u := by
      have hsplit : (⟨(h₀ : S), Pi.single p (u : V p)⟩ : SemiDirect K S (∀ k, V k)) =
          ⟨(h₀ : S), 0⟩ + ⟨0, Pi.single p (u : V p)⟩ := by ext <;> simp
      rw [deltaProj_apply, hsplit, map_add, hinl (h₀ : S), zero_add]
      rfl
    refine ⟨-χ ⟨a, haH⟩ + d, ?_⟩
    rw [← heq_in, hdp]
    simp [hθ0, hact, hd, add_smul]
  obtain ⟨c, hc⟩ := exists_eq_smul_of_forall_exists_apply_eq_smul T W.subtype hpt
  exact ⟨c, fun v hv ↦ LinearMap.congr_fun hc ⟨v, hv⟩⟩

private lemma weight_scalar_eq_of_not_root
    {K S : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [LieRing S] [LieAlgebra K S] [FiniteDimensional K S] [LieAlgebra.IsSemisimple K S]
    {κ : Type*} [Finite κ] [DecidableEq κ] {V : κ → Type*}
    [∀ k, AddCommGroup (V k)] [∀ k, Module K (V k)]
    [∀ k, LieRingModule S (V k)] [∀ k, LieModule K S (V k)] [∀ k, FiniteDimensional K (V k)]
    (hIrr : ∀ k, LieModule.IsIrreducible K S (V k))
    (hNtriv : ∀ k, ¬ LieModule.IsTrivial S (V k))
    (H : LieSubalgebra K S) [H.IsCartanSubalgebra]
    (e : Weight K H S → S) (he : IsSl2System e)
    (b : (LieAlgebra.IsKilling.rootSystem H).Base)
    {Δ : SemiDirect K S (∀ k, V k) →ₗ[K] SemiDirect K S (∀ k, V k)}
    (hΔ : IsLocalDerivation K (SemiDirect K S (∀ k, V k)) Δ)
    (hfst : ∀ z, (Δ z).fst = 0) (hinl : ∀ x : S, Δ ⟨x, 0⟩ = 0)
    {p : κ} (hθ : Subsingleton (S →ₗ⁅K,S⁆ V p))
    {β₁ β₂ : Weight K H (V p)} (hne : β₁ ≠ β₂)
    {v₁ v₂ : V p} (hv₁ : v₁ ∈ LieModule.weightSpace (V p) (β₁ : H → K)) (hv₁0 : v₁ ≠ 0)
    (hv₂ : v₂ ∈ LieModule.weightSpace (V p) (β₂ : H → K)) (hv₂0 : v₂ ≠ 0)
    {c₁ c₂ : K}
    (hT₁ : deltaProj Δ p p ⟨0, v₁⟩ = c₁ • v₁)
    (hT₂ : deltaProj Δ p p ⟨0, v₂⟩ = c₂ • v₂)
    (n : H.root → ℕ)
    (hn : (β₁ : H → K) - (β₂ : H → K) = ∑ α ∈ b.support, (n α : K) • (α.1 : H → K))
    (hnotroot : rootSpace H ((β₁ : H → K) - (β₂ : H → K)) = ⊥) :
    c₁ = c₂ := by
  classical
  let _ := hIrr p
  have hV : LieModule.maxTrivSubmodule K S (∀ k, V k) = ⊥ :=
    maxTrivSubmodule_pi_eq_bot hIrr hNtriv
  let _ : DirectSum.Decomposition (rootSubmodule H) :=
    (isInternal_genWeightSpace K H S).chooseDecomposition
  let _ : DirectSum.Decomposition (modSubmodule H (V p)) :=
    (TauCeti.isInternal_weightSpace K H (V p)).chooseDecomposition
  let xsum : S := ∑ α ∈ b.support, (n α : K) • e α.1
  obtain ⟨a, θ, π, hfa, hdp⟩ := deltaProj_eq_of_local_pointwise hV hΔ p p xsum (v₁ + v₂)
  have hxa : ⁅xsum, a⁆ = 0 := hfa.symm.trans (hfst ⟨xsum, Pi.single p (v₁ + v₂)⟩)
  have hax : ⁅a, xsum⁆ = 0 := by rw [← lie_skew, hxa, neg_zero]
  obtain ⟨h_a, c, rfl⟩ := exists_cartan_add_sum_root H e he a
  have hcoeff : ∀ α ∈ b.support, (n α : K) * α.1 h_a = 0 := by
    intro α hα
    have hproj := congrArg (homogeneousComponent (rootSubmodule H) α.1) hax
    rw [add_lie, lie_sum, map_add, map_sum, map_zero] at hproj
    have hcart : (∑ β ∈ b.support, homogeneousComponent (rootSubmodule H) α.1
        ⁅(h_a : S), (n β : K) • e β.1⁆) = ((n α : K) * α.1 h_a) • e α.1 := by
      rw [Finset.sum_eq_single α]
      · rw [lie_smul, ← LieSubalgebra.coe_bracket_of_module,
          IsKilling.lie_eq_smul_of_mem_rootSpace (he.mem_rootSpace α.1) h_a, smul_smul,
          map_smul, homogeneousComponent_apply_of_mem (rootSubmodule H) (he.mem_rootSpace α.1)]
      · intro β _ hneβ
        have hne' : (β.1 : H → K) ≠ α.1 :=
          fun h ↦ hneβ (Subtype.ext (DFunLike.coe_injective h))
        rw [lie_smul, ← LieSubalgebra.coe_bracket_of_module,
          IsKilling.lie_eq_smul_of_mem_rootSpace (he.mem_rootSpace β.1) h_a, smul_smul,
          map_smul, homogeneousComponent_rootSpace_eq_zero_of_ne H (he.mem_rootSpace β.1) hne',
          smul_zero]
      · intro hm
        exact absurd hα hm
    have hroots : homogeneousComponent (rootSubmodule H) α.1
        ⁅∑ γ : H.root, c γ • e γ.1, xsum⁆ = 0 := by
      rw [sum_lie, map_sum]
      refine Finset.sum_eq_zero fun γ _ ↦ ?_
      simp only [xsum, lie_sum, smul_lie, lie_smul, map_sum, map_smul]
      refine Finset.sum_eq_zero fun β hβ ↦ ?_
      have hmem := he.lie_mem_rootSpace_add γ.1 β.1
      have hne_add : (γ.1 : H → K) + β.1 ≠ α.1 := by
        intro heq
        apply b.sub_notMem_range_root hα hβ
        refine ⟨γ, ?_⟩
        ext x
        have hx := congrFun heq x
        simp only [Pi.add_apply, IsKilling.rootSystem_root_apply, LinearMap.sub_apply,
          Weight.toLinear_apply] at hx ⊢
        exact eq_sub_of_add_eq hx
      rw [homogeneousComponent_rootSpace_eq_zero_of_ne H hmem hne_add, smul_zero, smul_zero]
    rw [hcart, hroots, add_zero] at hproj
    exact (smul_eq_zero.mp hproj).resolve_right (he.ne_zero α.1 (H.isNonZero_coe_root α))
  have hβdiff : β₁ h_a - β₂ h_a = 0 := by
    have hval := congrFun hn h_a
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hval
    rw [hval]
    exact Finset.sum_eq_zero fun α hα ↦ hcoeff α hα
  have hθ0 : θ = 0 := Subsingleton.elim θ 0
  obtain ⟨c_y, hπ⟩ := TauCeti.exists_forall_apply_eq_smul (K := K) (L := S) (M := V p) π
  have hLHS : deltaProj Δ p p ⟨xsum, v₁ + v₂⟩ = c₁ • v₁ + c₂ • v₂ := by
    have hsplit : (⟨xsum, Pi.single p (v₁ + v₂)⟩ : SemiDirect K S (∀ k, V k)) =
        ⟨xsum, 0⟩ + ⟨0, Pi.single p (v₁ + v₂)⟩ := by ext <;> simp
    have hadd : (⟨0, v₁ + v₂⟩ : SemiDirect K S (V p)) = ⟨0, v₁⟩ + ⟨0, v₂⟩ := by ext <;> simp
    rw [deltaProj_apply, hsplit, map_add, hinl xsum, zero_add]
    change deltaProj Δ p p ⟨0, v₁ + v₂⟩ = _
    rw [hadd, map_add, hT₁, hT₂]
  have hRHS : deltaProj Δ p p ⟨xsum, v₁ + v₂⟩ =
      -⁅(h_a : S) + ∑ γ : H.root, c γ • e γ.1, v₁ + v₂⁆ + c_y • (v₁ + v₂) := by
    rw [hdp]
    simp [hθ0, hπ (v₁ + v₂)]
  have heq : c₁ • v₁ + c₂ • v₂ =
      -⁅(h_a : S) + ∑ γ : H.root, c γ • e γ.1, v₁ + v₂⁆ + c_y • (v₁ + v₂) :=
    hLHS.symm.trans hRHS
  have hne_coe : (β₁ : H → K) ≠ β₂ := fun h ↦ hne (DFunLike.coe_injective h)
  have hnotroot_neg : rootSpace H ((β₂ : H → K) - β₁) = ⊥ := by
    have hneg_eq : (β₂ : H → K) - β₁ = -((β₁ : H → K) - β₂) := by ext x; simp
    rw [hneg_eq]
    exact rootSpace_neg_eq_bot_of_rootSpace_eq_bot (sub_ne_zero.mpr hne_coe) hnotroot
  have hc₁ : c₁ = -β₁ h_a + c_y := by
    have hproj := congrArg (homogeneousComponent (modSubmodule H (V p)) β₁) heq
    rw [map_add, map_smul, map_smul,
      homogeneousComponent_apply_of_mem (modSubmodule H (V p)) hv₁,
      homogeneousComponent_weightSpace_eq_zero_of_ne H hv₂ hne_coe.symm, smul_zero, add_zero,
      map_add, map_neg, lie_add, map_add,
      homogeneousComponent_rootAct_self H e he h_a c hv₁,
      homogeneousComponent_rootAct_eq_zero H e he h_a c hv₂ hne hnotroot, add_zero,
      map_smul, map_add, homogeneousComponent_apply_of_mem (modSubmodule H (V p)) hv₁,
      homogeneousComponent_weightSpace_eq_zero_of_ne H hv₂ hne_coe.symm, add_zero,
      ← neg_smul, ← add_smul] at hproj
    exact smul_eq_smul_of_ne_zero hv₁0 hproj
  have hc₂ : c₂ = -β₂ h_a + c_y := by
    have hproj := congrArg (homogeneousComponent (modSubmodule H (V p)) β₂) heq
    rw [map_add, map_smul, map_smul,
      homogeneousComponent_weightSpace_eq_zero_of_ne H hv₁ hne_coe, smul_zero, zero_add,
      homogeneousComponent_apply_of_mem (modSubmodule H (V p)) hv₂,
      map_add, map_neg, lie_add, map_add,
      homogeneousComponent_rootAct_eq_zero H e he h_a c hv₁ hne.symm hnotroot_neg,
      homogeneousComponent_rootAct_self H e he h_a c hv₂, zero_add,
      map_smul, map_add, homogeneousComponent_weightSpace_eq_zero_of_ne H hv₁ hne_coe,
      homogeneousComponent_apply_of_mem (modSubmodule H (V p)) hv₂, zero_add,
      ← neg_smul, ← add_smul] at hproj
    exact smul_eq_smul_of_ne_zero hv₂0 hproj
  rw [hc₁, hc₂, sub_eq_zero.mp hβdiff]

private lemma weight_scalar_eq_sub_root
    {K S : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [LieRing S] [LieAlgebra K S] [FiniteDimensional K S] [LieAlgebra.IsSemisimple K S]
    {κ : Type*} [Finite κ] [DecidableEq κ] {V : κ → Type*}
    [∀ k, AddCommGroup (V k)] [∀ k, Module K (V k)]
    [∀ k, LieRingModule S (V k)] [∀ k, LieModule K S (V k)] [∀ k, FiniteDimensional K (V k)]
    (hIrr : ∀ k, LieModule.IsIrreducible K S (V k))
    (hNtriv : ∀ k, ¬ LieModule.IsTrivial S (V k))
    (H : LieSubalgebra K S) [H.IsCartanSubalgebra]
    (e : Weight K H S → S) (he : IsSl2System e)
    {Δ : SemiDirect K S (∀ k, V k) →ₗ[K] SemiDirect K S (∀ k, V k)}
    (hΔ : IsLocalDerivation K (SemiDirect K S (∀ k, V k)) Δ)
    (hfst : ∀ z, (Δ z).fst = 0) (hinl : ∀ x : S, Δ ⟨x, 0⟩ = 0)
    {p : κ} (hθ : Subsingleton (S →ₗ⁅K,S⁆ V p))
    (α : H.root) (χ : Weight K H (V p)) {v : V p}
    (hv : v ∈ LieModule.weightSpace (V p) (χ : H → K)) (hf : ⁅e (-α.1), v⁆ ≠ 0)
    {c₁ c₂ : K}
    (hT₁ : ∀ u ∈ LieModule.weightSpace (V p) (χ : H → K), deltaProj Δ p p ⟨0, u⟩ = c₁ • u)
    (hT₂ : ∀ w ∈ LieModule.weightSpace (V p) ((χ : H → K) - (α.1 : H → K)),
      deltaProj Δ p p ⟨0, w⟩ = c₂ • w) :
    c₁ = c₂ := by
  classical
  let _ := hIrr p
  have hV : LieModule.maxTrivSubmodule K S (∀ k, V k) = ⊥ :=
    maxTrivSubmodule_pi_eq_bot hIrr hNtriv
  obtain ⟨v_r, w_r, t₀, _, hv_r, hw_r, hw_r_ne, hw_r_eq, he_wr⟩ :=
    exists_sl2_lowering_pair H e he α χ hv hf
  have hv_r_ne : v_r ≠ 0 := by
    intro h0
    apply hw_r_ne
    rw [← hw_r_eq, h0, lie_zero, neg_zero]
  have hχ'_ne_bot : LieModule.genWeightSpace (V p) ((χ : H → K) - (α.1 : H → K)) ≠ ⊥ := by
    intro hbot
    apply hw_r_ne
    have hmem := weightSpace_le_genWeightSpace (V p) ((χ : H → K) - (α.1 : H → K)) hw_r
    rwa [hbot, LieSubmodule.mem_bot] at hmem
  let χ' : Weight K H (V p) := ⟨(χ : H → K) - (α.1 : H → K), hχ'_ne_bot⟩
  have hne_χ_coe : (χ : H → K) ≠ χ' := by
    intro h
    apply H.isNonZero_coe_root α
    ext x
    have hx := congrFun h x
    change (χ : H → K) x = (χ : H → K) x - α.1 x at hx
    simp only [Pi.zero_apply]
    exact sub_eq_self.mp hx.symm
  let _ : DirectSum.Decomposition (rootSubmodule H) :=
    (isInternal_genWeightSpace K H S).chooseDecomposition
  let _ : DirectSum.Decomposition (modSubmodule H (V p)) :=
    (TauCeti.isInternal_weightSpace K H (V p)).chooseDecomposition
  let xz : S := e α.1 + t₀ • e (-α.1)
  obtain ⟨a, θ, π, hfa, hdp⟩ := deltaProj_eq_of_local_pointwise hV hΔ p p xz (v_r + w_r)
  have hxa : ⁅xz, a⁆ = 0 := hfa.symm.trans (hfst ⟨xz, Pi.single p (v_r + w_r)⟩)
  obtain ⟨h_a, c, rfl⟩ := exists_cartan_add_sum_root H e he a
  have hbr_xz_h : ⁅xz, (h_a : S)⁆ = -α.1 h_a • e α.1 + (t₀ * α.1 h_a) • e (-α.1) := by
    have h1 : ⁅e α.1, (h_a : S)⁆ = -α.1 h_a • e α.1 := by
      rw [← lie_skew, ← LieSubalgebra.coe_bracket_of_module,
        IsKilling.lie_eq_smul_of_mem_rootSpace (he.mem_rootSpace α.1) h_a, neg_smul]
    have h2 : ⁅e (-α.1), (h_a : S)⁆ = α.1 h_a • e (-α.1) := by
      rw [← lie_skew, ← LieSubalgebra.coe_bracket_of_module,
        IsKilling.lie_eq_smul_of_mem_rootSpace (he.mem_rootSpace (-α.1)) h_a, Weight.coe_neg,
        Pi.neg_apply, neg_smul, neg_neg]
    simp only [xz, add_lie, smul_lie, h1, h2, smul_smul]
  have hα_h : α.1 h_a = 0 := by
    have hproj := congrArg (homogeneousComponent (rootSubmodule H) α.1) hxa
    rw [lie_add, lie_sum, map_add, map_sum, map_zero] at hproj
    have hne_neg : ((-α.1 : Weight K H S) : H → K) ≠ α.1 := fun h ↦
      TauCeti.Weight.ne_neg_of_isNonZero (H.isNonZero_coe_root α) (DFunLike.coe_injective h).symm
    have hcart : homogeneousComponent (rootSubmodule H) α.1 ⁅xz, (h_a : S)⁆ =
        -α.1 h_a • e α.1 := by
      rw [hbr_xz_h, map_add, map_smul, map_smul,
        homogeneousComponent_apply_of_mem (rootSubmodule H) (he.mem_rootSpace α.1),
        homogeneousComponent_rootSpace_eq_zero_of_ne H (he.mem_rootSpace (-α.1)) hne_neg,
        smul_zero, add_zero]
    have hroots : (∑ γ : H.root, homogeneousComponent (rootSubmodule H) α.1
        ⁅xz, c γ • e γ.1⁆) = 0 := by
      refine Finset.sum_eq_zero fun γ _ ↦ ?_
      simp only [xz, add_lie, smul_lie, lie_smul, map_add, map_smul]
      have h1_ne : (α.1 : H → K) + γ.1 ≠ α.1 := by
        intro h
        apply H.isNonZero_coe_root γ
        ext x
        have hx := congrFun h x
        simp only [Pi.add_apply, Pi.zero_apply] at hx ⊢
        exact add_left_cancel (hx.trans (add_zero _).symm)
      have h2_ne : ((-α.1 : Weight K H S) : H → K) + γ.1 ≠ α.1 := by
        intro h
        have h2eq : (γ.1 : H → K) = 2 • (α.1 : H → K) := by
          ext x
          have hx := congrFun h x
          rw [Pi.add_apply, Weight.coe_neg, Pi.neg_apply] at hx
          rw [Pi.smul_apply, nsmul_eq_mul]
          linear_combination hx
        apply γ.1.genWeightSpace_ne_bot
        change rootSpace H (γ.1 : H → K) = ⊥
        rw [h2eq]
        exact IsKilling.rootSpace_two_smul α.1 (H.isNonZero_coe_root α)
      simp only [homogeneousComponent_rootSpace_eq_zero_of_ne H
          (he.lie_mem_rootSpace_add α.1 γ.1) h1_ne,
        homogeneousComponent_rootSpace_eq_zero_of_ne H
          (he.lie_mem_rootSpace_add (-α.1) γ.1) h2_ne,
        smul_zero, add_zero]
    rw [hcart, hroots, add_zero] at hproj
    exact neg_eq_zero.mp ((smul_eq_zero.mp hproj).resolve_right
      (he.ne_zero α.1 (H.isNonZero_coe_root α)))
  have hw0_ne_bot : rootSpace H (0 : H → K) ≠ ⊥ := by
    rw [rootSpace_zero_eq K S H]
    intro hbot
    have hmem : (IsKilling.coroot α.1 : S) ∈ H.toLieSubmodule :=
      (IsKilling.coroot α.1).2
    rw [hbot, LieSubmodule.mem_bot] at hmem
    exact (he.isSl2Triple α.1 (H.isNonZero_coe_root α)).h_ne_zero hmem
  let w0 : Weight K H S := ⟨0, hw0_ne_bot⟩
  have hmem_cor : (IsKilling.coroot α.1 : S) ∈ rootSubmodule H w0 := by
    change (IsKilling.coroot α.1 : S) ∈ (rootSpace H (0 : H → K)).toSubmodule
    rw [rootSpace_zero_eq K S H]
    exact (IsKilling.coroot α.1).2
  have hzero_coeff : c (-α) = t₀ * c α := by
    have hproj := congrArg (homogeneousComponent (rootSubmodule H) w0) hxa
    rw [lie_add, lie_sum, map_add, map_sum, map_zero] at hproj
    have hcart : homogeneousComponent (rootSubmodule H) w0 ⁅xz, (h_a : S)⁆ = 0 := by
      rw [hbr_xz_h, map_add, map_smul, map_smul,
        homogeneousComponent_rootSpace_eq_zero_of_ne H (he.mem_rootSpace α.1)
          (fun h ↦ H.isNonZero_coe_root α (by change (α.1 : H → K) = 0; rw [h]; rfl)),
        homogeneousComponent_rootSpace_eq_zero_of_ne H (he.mem_rootSpace (-α.1))
          (fun h ↦ (H.isNonZero_coe_root α).neg
            (by change ((-α.1 : Weight K H S) : H → K) = 0; rw [h]; rfl)),
        smul_zero, smul_zero, add_zero]
    have hsum1 : (∑ γ : H.root, homogeneousComponent (rootSubmodule H) w0
        ⁅e α.1, c γ • e γ.1⁆) = c (-α) • (IsKilling.coroot α.1 : S) := by
      rw [Finset.sum_eq_single (-α)]
      · have hbr : ⁅e α.1, e ((-α).1)⁆ = (IsKilling.coroot α.1 : S) := by
          rw [IsKilling.val_neg_root]
          exact he.lie_neg α.1 (H.isNonZero_coe_root α)
        rw [lie_smul, hbr, map_smul, homogeneousComponent_apply_of_mem (rootSubmodule H) hmem_cor]
      · intro γ _ hne
        have hne_w0 : (α.1 : H → K) + γ.1 ≠ w0 := by
          intro h
          apply hne
          ext x
          have hx := congrFun h x
          change α.1 x + γ.1 x = 0 at hx
          rw [IsKilling.val_neg_root, Weight.coe_neg, Pi.neg_apply]
          linear_combination hx
        rw [lie_smul, map_smul,
          homogeneousComponent_rootSpace_eq_zero_of_ne H (he.lie_mem_rootSpace_add α.1 γ.1) hne_w0,
          smul_zero]
      · intro hm
        exact absurd (Finset.mem_univ (-α)) hm
    have hsum2 : (∑ γ : H.root, homogeneousComponent (rootSubmodule H) w0
        ⁅t₀ • e (-α.1), c γ • e γ.1⁆) = -(t₀ * c α) • (IsKilling.coroot α.1 : S) := by
      rw [Finset.sum_eq_single α]
      · have hbr : ⁅e (-α.1), e α.1⁆ = -(IsKilling.coroot α.1 : S) := by
          rw [← lie_skew, he.lie_neg α.1 (H.isNonZero_coe_root α)]
        rw [smul_lie, lie_smul, hbr, smul_neg, smul_neg, smul_smul, map_neg, map_smul,
          homogeneousComponent_apply_of_mem (rootSubmodule H) hmem_cor, ← neg_smul]
      · intro γ _ hne
        have hne_w0 : ((-α.1 : Weight K H S) : H → K) + γ.1 ≠ w0 := by
          intro h
          apply hne
          ext x
          have hx := congrFun h x
          change -α.1 x + γ.1 x = 0 at hx
          linear_combination hx
        rw [smul_lie, lie_smul, map_smul, map_smul,
          homogeneousComponent_rootSpace_eq_zero_of_ne H
            (he.lie_mem_rootSpace_add (-α.1) γ.1) hne_w0,
          smul_zero, smul_zero]
      · intro hm
        exact absurd (Finset.mem_univ α) hm
    have hsplit : (∑ γ : H.root, homogeneousComponent (rootSubmodule H) w0
        ⁅xz, c γ • e γ.1⁆) =
        (c (-α) - t₀ * c α) • (IsKilling.coroot α.1 : S) := by
      simp only [xz, add_lie, map_add, Finset.sum_add_distrib]
      rw [hsum1, hsum2, sub_smul, sub_eq_add_neg, neg_smul]
    rw [hcart, zero_add, hsplit] at hproj
    exact sub_eq_zero.mp ((smul_eq_zero.mp hproj).resolve_right
      (he.isSl2Triple α.1 (H.isNonZero_coe_root α)).h_ne_zero)
  have hθ0 : θ = 0 := Subsingleton.elim θ 0
  obtain ⟨c_z, hπ⟩ := TauCeti.exists_forall_apply_eq_smul (K := K) (L := S) (M := V p) π
  have hLHS : deltaProj Δ p p ⟨xz, v_r + w_r⟩ = c₁ • v_r + c₂ • w_r := by
    have hsplit : (⟨xz, Pi.single p (v_r + w_r)⟩ : SemiDirect K S (∀ k, V k)) =
        ⟨xz, 0⟩ + ⟨0, Pi.single p (v_r + w_r)⟩ := by ext <;> simp
    have hadd : (⟨0, v_r + w_r⟩ : SemiDirect K S (V p)) = ⟨0, v_r⟩ + ⟨0, w_r⟩ := by ext <;> simp
    rw [deltaProj_apply, hsplit, map_add, hinl xz, zero_add]
    change deltaProj Δ p p ⟨0, v_r + w_r⟩ = _
    rw [hadd, map_add, hT₁ v_r hv_r, hT₂ w_r hw_r]
  have hRHS : deltaProj Δ p p ⟨xz, v_r + w_r⟩ =
      -⁅(h_a : S) + ∑ γ : H.root, c γ • e γ.1, v_r + w_r⁆ + c_z • (v_r + w_r) := by
    rw [hdp]
    simp [hθ0, hπ (v_r + w_r)]
  have heq : c₁ • v_r + c₂ • w_r =
      -⁅(h_a : S) + ∑ γ : H.root, c γ • e γ.1, v_r + w_r⁆ + c_z • (v_r + w_r) :=
    hLHS.symm.trans hRHS
  have hχ_eq : (χ : H → K) = (α.1 : H → K) + χ' := by
    ext x
    change (χ : H → K) x = α.1 x + ((χ : H → K) x - α.1 x)
    ring
  have hχ'_eq : (χ' : H → K) = ((-α).1 : H → K) + χ := by
    ext x
    change (χ : H → K) x - α.1 x = (-α).1 x + (χ : H → K) x
    rw [IsKilling.val_neg_root, Weight.coe_neg, Pi.neg_apply]
    ring
  have hw_r' : w_r ∈ LieModule.weightSpace (V p) (χ' : H → K) := hw_r
  have hc₁ : c₁ = -χ h_a + c α * t₀ + c_z := by
    have hproj := congrArg (homogeneousComponent (modSubmodule H (V p)) χ) heq
    have hbr_w : ⁅e α.1, w_r⁆ = -(t₀ • v_r) := neg_eq_iff_eq_neg.mp he_wr
    rw [map_add, map_smul, map_smul,
      homogeneousComponent_apply_of_mem (modSubmodule H (V p)) hv_r,
      homogeneousComponent_weightSpace_eq_zero_of_ne H hw_r' hne_χ_coe.symm, smul_zero, add_zero,
      map_add, map_neg, lie_add, map_add,
      homogeneousComponent_rootAct_self H e he h_a c hv_r,
      homogeneousComponent_rootAct_add H e he h_a c hw_r' hχ_eq, hbr_w,
      map_smul, map_add, homogeneousComponent_apply_of_mem (modSubmodule H (V p)) hv_r,
      homogeneousComponent_weightSpace_eq_zero_of_ne H hw_r' hne_χ_coe.symm, add_zero] at hproj
    have hlin : c₁ • v_r = (-χ h_a + c α * t₀ + c_z) • v_r := by
      rw [hproj]
      module
    exact smul_eq_smul_of_ne_zero hv_r_ne hlin
  have hc₂ : c₂ = -χ' h_a + c (-α) + c_z := by
    have hproj := congrArg (homogeneousComponent (modSubmodule H (V p)) χ') heq
    have hbr_v : ⁅e ((-α).1), v_r⁆ = -w_r := by
      rw [IsKilling.val_neg_root, ← hw_r_eq, neg_neg]
    rw [map_add, map_smul, map_smul,
      homogeneousComponent_weightSpace_eq_zero_of_ne H hv_r hne_χ_coe, smul_zero, zero_add,
      homogeneousComponent_apply_of_mem (modSubmodule H (V p)) hw_r',
      map_add, map_neg, lie_add, map_add,
      homogeneousComponent_rootAct_add H e he h_a c hv_r hχ'_eq, hbr_v,
      homogeneousComponent_rootAct_self H e he h_a c hw_r',
      map_smul, map_add, homogeneousComponent_weightSpace_eq_zero_of_ne H hv_r hne_χ_coe,
      homogeneousComponent_apply_of_mem (modSubmodule H (V p)) hw_r', zero_add] at hproj
    have hlin : c₂ • w_r = (-χ' h_a + c (-α) + c_z) • w_r := by
      rw [hproj]
      module
    exact smul_eq_smul_of_ne_zero hw_r_ne hlin
  have hχ'_val : χ' h_a = χ h_a := by
    change (χ : H → K) h_a - α.1 h_a = χ h_a
    rw [hα_h, sub_zero]
  rw [hc₁, hc₂, hχ'_val, hzero_coeff, mul_comm t₀ (c α)]

end WeightSpaceScalars

/-! ### Diagonal scalarity and main Lemma 2.3 -/

section MainLemma23

/-- On each irreducible summand `V p`, a local derivation `Δ` on `SemiDirect K S (∀ k, V k)` with
`∀ z, (Δ z).fst = 0`, `∀ x : S, Δ ⟨x, 0⟩ = 0`, and `Subsingleton (S →ₗ⁅K,S⁆ V p)` acts on the
`(p, p)` block as multiplication by a single scalar `c : K`. -/
theorem exists_scalar_diag_of_vanish_fst_zero_inl
    {K S : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [LieRing S] [LieAlgebra K S] [FiniteDimensional K S] [LieAlgebra.IsSemisimple K S]
    {κ : Type*} [Finite κ] [DecidableEq κ] {V : κ → Type*}
    [∀ k, AddCommGroup (V k)] [∀ k, Module K (V k)]
    [∀ k, LieRingModule S (V k)] [∀ k, LieModule K S (V k)] [∀ k, FiniteDimensional K (V k)]
    (hIrr : ∀ k, LieModule.IsIrreducible K S (V k))
    (hNtriv : ∀ k, ¬ LieModule.IsTrivial S (V k))
    {Δ : SemiDirect K S (∀ k, V k) →ₗ[K] SemiDirect K S (∀ k, V k)}
    (hΔ : IsLocalDerivation K (SemiDirect K S (∀ k, V k)) Δ)
    (hfst : ∀ z, (Δ z).fst = 0) (hinl : ∀ x : S, Δ ⟨x, 0⟩ = 0)
    {p : κ} (hθ : Subsingleton (S →ₗ⁅K,S⁆ V p)) :
    ∃ c : K, ∀ v : V p, deltaProj Δ p p ⟨0, v⟩ = c • v := by
  classical
  let _ := hIrr p
  obtain ⟨x₀, hxCartan⟩ := LieAlgebra.exists_isCartanSubalgebra_engel K S
  let H : LieSubalgebra K S := LieSubalgebra.engel K x₀
  let _ : H.IsCartanSubalgebra := hxCartan
  obtain ⟨e, he⟩ := TauCeti.exists_isSl2System K H (L := S)
  obtain ⟨b⟩ := RootPairing.nonempty_base (LieAlgebra.IsKilling.rootSystem H)
  obtain ⟨h₀, hh₀⟩ := LieSubalgebra.exists_forall_root_apply_ne_zero H
  have hweight_scal : ∀ χ : Weight K H (V p),
      ∃ c : K, ∀ v ∈ LieModule.weightSpace (V p) (χ : H → K),
        deltaProj Δ p p ⟨0, v⟩ = c • v :=
    exists_weightSpace_scalar hIrr hNtriv H e he h₀ hh₀ hΔ hfst hinl hθ
  choose Λ hΛ using hweight_scal
  obtain ⟨lam, v₀, hv₀, hgen⟩ :=
    TauCeti.exists_isHighestWeightVector_and_lieSpan_eq_top (M := V p) b
  let χ₀ : Weight K H (V p) := hv₀.weight
  let c₀ : K := Λ χ₀
  let T := deltaProjZero Δ p p
  let N : Submodule K (V p) := LinearMap.ker (T - c₀ • LinearMap.id)
  have hv₀N : v₀ ∈ N := by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero]
    have hv₀_mem : v₀ ∈ LieModule.weightSpace (V p) (χ₀ : H → K) := by
      rw [← TauCeti.genWeightSpace_eq_weightSpace, hv₀.coe_weight]
      exact hv₀.mem_genWeightSpace
    exact hΛ χ₀ v₀ hv₀_mem
  have hstab : ∀ x ∈ TauCeti.negativeNilradical H b, ∀ m ∈ N, ⁅x, m⁆ ∈ N := by
    let _ : DirectSum.Decomposition (modSubmodule H (V p)) :=
      (TauCeti.isInternal_weightSpace K H (V p)).chooseDecomposition
    let bneg := TauCeti.negativeNilradicalBasis H b
    have hneg_vec : ∀ (i : TauCeti.posRoots (LieAlgebra.IsKilling.rootSystem H) b)
        (χ : Weight K H (V p)) (u : V p),
        u ∈ LieModule.weightSpace (V p) (χ : H → K) →
        Λ χ = c₀ →
        ⁅(bneg i : S), u⁆ ∈ N := by
      intro i χ u hu hΛχ
      have hspan : (bneg i : S) ∈ K ∙ e (-i.1.1) := by
        dsimp only [bneg]
        rw [← he.toSubmodule_rootSpace_eq_span (-i.1.1) (H.isNonZero_coe_root i.1).neg]
        have hmem := TauCeti.negativeNilradicalBasis_mem_rootSpace b i
        rwa [← Weight.coe_neg] at hmem
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hspan
      rw [← hr, smul_lie]
      refine N.smul_mem r ?_
      by_cases hf0 : ⁅e (-i.1.1), u⁆ = 0
      · rw [hf0]
        exact N.zero_mem
      · have hmem' : ⁅e (-i.1.1), u⁆ ∈
            LieModule.weightSpace (V p) ((χ : H → K) - (i.1.1 : H → K)) := by
          have hmem_add := lie_root_mem_weightSpace H (he.mem_rootSpace (-i.1.1)) hu
          have heq : ((-i.1.1 : Weight K H S) : H → K) + χ = (χ : H → K) - (i.1.1 : H → K) := by
            rw [Weight.coe_neg]
            abel
          rwa [heq] at hmem_add
        have hne_bot : LieModule.genWeightSpace (V p) ((χ : H → K) - (i.1.1 : H → K)) ≠ ⊥ := by
          intro hbot
          apply hf0
          have h1 := weightSpace_le_genWeightSpace (V p) ((χ : H → K) - (i.1.1 : H → K)) hmem'
          rwa [hbot, LieSubmodule.mem_bot] at h1
        let χ' : Weight K H (V p) := ⟨(χ : H → K) - (i.1.1 : H → K), hne_bot⟩
        have hΛ_eq : Λ χ = Λ χ' :=
          weight_scalar_eq_sub_root hIrr hNtriv H e he hΔ hfst hinl hθ i.1 χ hu hf0
            (hΛ χ) (hΛ χ')
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
          sub_eq_zero]
        have hT := hΛ χ' ⁅e (-i.1.1), u⁆ hmem'
        rwa [← hΛ_eq, hΛχ] at hT
    intro x hx m hm
    have hm_comp : ∀ χ : Weight K H (V p),
        Λ χ ≠ c₀ → homogeneousComponent (modSubmodule H (V p)) χ m = 0 := by
      intro χ hne
      have hm_ker : T m - c₀ • m = 0 := by
        simpa [N, LinearMap.mem_ker] using hm
      have hsum_T : T m = ∑ ψ : Weight K H (V p),
          Λ ψ • homogeneousComponent (modSubmodule H (V p)) ψ m := by
        conv_lhs => rw [← sum_homogeneousComponent_weightSpace H m, map_sum]
        refine Finset.sum_congr rfl fun ψ _ ↦ ?_
        exact hΛ ψ _ (homogeneousComponent_mem (modSubmodule H (V p)) ψ m)
      have hsum_sub : ∑ ψ : Weight K H (V p),
          (Λ ψ - c₀) • homogeneousComponent (modSubmodule H (V p)) ψ m = 0 := by
        have hsum_m : c₀ • m = ∑ ψ : Weight K H (V p),
            c₀ • homogeneousComponent (modSubmodule H (V p)) ψ m := by
          conv_lhs => rw [← sum_homogeneousComponent_weightSpace H m, Finset.smul_sum]
        rw [hsum_T, hsum_m, ← Finset.sum_sub_distrib] at hm_ker
        simpa only [sub_smul] using hm_ker
      have hproj := congrArg (homogeneousComponent (modSubmodule H (V p)) χ) hsum_sub
      rw [map_sum, map_zero, Finset.sum_eq_single χ] at hproj
      · have hmemχ := homogeneousComponent_mem (modSubmodule H (V p)) χ m
        rw [map_smul, homogeneousComponent_apply_of_mem (modSubmodule H (V p)) hmemχ] at hproj
        exact (smul_eq_zero.mp hproj).resolve_left (sub_ne_zero.mpr hne)
      · intro ψ _ hneψ
        have hmemψ := homogeneousComponent_mem (modSubmodule H (V p)) ψ m
        rw [map_smul, homogeneousComponent_apply_of_mem_ne (modSubmodule H (V p)) hmemψ hneψ,
          smul_zero]
      · intro hm_univ
        exact absurd (Finset.mem_univ χ) hm_univ
    have hx_repr : (⟨x, hx⟩ : TauCeti.negativeNilradical H b) =
        ∑ i : TauCeti.posRoots (LieAlgebra.IsKilling.rootSystem H) b,
          bneg.repr ⟨x, hx⟩ i • bneg i :=
      (bneg.sum_repr ⟨x, hx⟩).symm
    have hx_val : x = ∑ i : TauCeti.posRoots (LieAlgebra.IsKilling.rootSystem H) b,
        bneg.repr ⟨x, hx⟩ i • (bneg i : S) := by
      simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using
        congrArg Subtype.val hx_repr
    rw [hx_val, sum_lie]
    refine N.sum_mem fun i _ ↦ ?_
    rw [smul_lie]
    refine N.smul_mem _ ?_
    have hm_eq : m = ∑ χ : Weight K H (V p),
        homogeneousComponent (modSubmodule H (V p)) χ m :=
      (sum_homogeneousComponent_weightSpace H m).symm
    rw [hm_eq, lie_sum]
    refine N.sum_mem fun χ _ ↦ ?_
    by_cases hΛχ : Λ χ = c₀
    · exact hneg_vec i χ _ (homogeneousComponent_mem (modSubmodule H (V p)) χ m) hΛχ
    · rw [hm_comp χ hΛχ, lie_zero]
      exact N.zero_mem
  have hNtop : N = ⊤ :=
    TauCeti.eq_top_of_isHighestWeightVector_of_lieSpan_eq_top hv₀ hgen hv₀N hstab
  refine ⟨c₀, fun v ↦ ?_⟩
  have hvN : v ∈ N := hNtop ▸ trivial
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    sub_eq_zero] at hvN
  exact hvN

/-- If `S` is finite-dimensional semisimple over an algebraically closed characteristic-zero field
`K`, `V : κ → Type*` is a finite family of nontrivial irreducible `S`-modules with
`Subsingleton (S →ₗ⁅K,S⁆ V k)` for all `k`, and `Δ` is a local derivation on
`SemiDirect K S (∀ k, V k)` satisfying `∀ z, (Δ z).fst = 0`, then `Δ` is a global derivation. -/
theorem exists_derivation_of_isLocalDerivation_nonAdjoint_case
    {K S : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [LieRing S] [LieAlgebra K S] [FiniteDimensional K S] [LieAlgebra.IsSemisimple K S]
    {κ : Type*} [Finite κ] {V : κ → Type*}
    [∀ k, AddCommGroup (V k)] [∀ k, Module K (V k)]
    [∀ k, LieRingModule S (V k)] [∀ k, LieModule K S (V k)] [∀ k, FiniteDimensional K (V k)]
    (hIrr : ∀ k, LieModule.IsIrreducible K S (V k))
    (hNtriv : ∀ k, ¬ LieModule.IsTrivial S (V k))
    (hθ : ∀ k, Subsingleton (S →ₗ⁅K,S⁆ V k))
    {Δ : SemiDirect K S (∀ k, V k) →ₗ[K] SemiDirect K S (∀ k, V k)}
    (hΔ : IsLocalDerivation K (SemiDirect K S (∀ k, V k)) Δ)
    (hfst : ∀ z, (Δ z).fst = 0) :
    ∃ D : RightLeibnizDerivation K (SemiDirect K S (∀ k, V k)),
      (D : SemiDirect K S (∀ k, V k) →ₗ[K] SemiDirect K S (∀ k, V k)) = Δ := by
  classical
  let _ : Fintype κ := Fintype.ofFinite κ
  have hV : LieModule.maxTrivSubmodule K S (∀ k, V k) = ⊥ :=
    maxTrivSubmodule_pi_eq_bot hIrr hNtriv
  have hinl : ∀ x : S, Δ ⟨x, 0⟩ = 0 := by
    intro x
    obtain ⟨D, hD⟩ := hΔ ⟨x, 0⟩
    obtain ⟨a, θ', π', hDa⟩ := derivation_eq_rightMul_add_of_isSemisimple_pi hV D
    ext q
    · exact hfst ⟨x, 0⟩
    · have hqsnd := (hDa x 0 q).2
      have hDq : (Δ ⟨x, 0⟩).snd q = (D ⟨x, 0⟩).snd q :=
        congrArg (fun u : SemiDirect K S (∀ k, V k) ↦ u.snd q) hD
      rw [hDq, hqsnd, Pi.zero_apply, lie_zero, neg_zero, zero_add,
        Subsingleton.elim (θ' q) 0]
      simp
  have hblk : ∀ p q : κ, ∃ π : V p →ₗ⁅K,S⁆ V q,
      ∀ v : V p, deltaProj Δ p q ⟨0, v⟩ = π v := by
    intro p q
    by_cases hpq : p = q
    · subst hpq
      obtain ⟨c, hc⟩ :=
        exists_scalar_diag_of_vanish_fst_zero_inl hIrr hNtriv hΔ hfst hinl (hθ p)
      exact ⟨{ toLinearMap := c • LinearMap.id
               map_lie' := fun {s v} ↦ by
                 change c • ⁅s, v⁆ = ⁅s, c • v⁆
                 rw [lie_smul] }, hc⟩
    · exact exists_lieModuleHom_offdiag hIrr hNtriv hΔ hpq
  choose π hπ using hblk
  let π₀ : (∀ k, V k) →ₗ⁅K,S⁆ (∀ k, V k) :=
    { toFun := fun v q ↦ ∑ p : κ, π p q (v p)
      map_add' := fun u v ↦ funext fun q ↦ by
        simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun r v ↦ funext fun q ↦ by
        simp only [Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum]
      map_lie' := fun {s v} ↦ funext fun q ↦ by
        simp only [pi_lie_apply, LieModuleHom.map_lie, lie_sum] }
  let fstHom : SemiDirect K S (∀ k, V k) →ₗ[K] S :=
    { toFun := SemiDirect.fst
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let sndHom : SemiDirect K S (∀ k, V k) →ₗ[K] (∀ k, V k) :=
    { toFun := SemiDirect.snd
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine ⟨semiDirectDerivOfParts (0 : S) (0 : S →ₗ⁅K,S⁆ (∀ k, V k)) π₀, LinearMap.ext fun z ↦ ?_⟩
  ext q
  · change ⁅z.fst, (0 : S)⁆ = (Δ z).fst
    rw [lie_zero, hfst z]
  · change -⁅(0 : S), z.snd q⁆ + (0 : S →ₗ⁅K,S⁆ (∀ k, V k)) z.fst q +
      ∑ p : κ, π p q (z.snd p) = (Δ z).snd q
    rw [zero_lie, neg_zero, zero_add]
    simp only [FunLike.coe_zero, Pi.zero_apply, zero_add]
    have hz : z = ⟨z.fst, 0⟩ + ∑ p : κ, (⟨0, Pi.single p (z.snd p)⟩ :
        SemiDirect K S (∀ k, V k)) := by
      ext
      · have hsum_fst : (∑ p : κ, (⟨0, Pi.single p (z.snd p)⟩ :
            SemiDirect K S (∀ k, V k))).fst = 0 := by
          change fstHom (∑ p : κ, (⟨0, Pi.single p (z.snd p)⟩ : SemiDirect K S (∀ k, V k))) = 0
          rw [map_sum]
          simp [fstHom]
        simp [hsum_fst]
      · simp only [SemiDirect.add_snd, zero_add]
        have hsum_snd : (∑ p : κ, (⟨0, Pi.single p (z.snd p)⟩ :
            SemiDirect K S (∀ k, V k))).snd = ∑ p : κ, Pi.single p (z.snd p) :=
          map_sum sndHom _ Finset.univ
        rw [hsum_snd, Finset.univ_sum_single]
    conv_rhs => rw [hz, map_add, hinl z.fst, zero_add, map_sum]
    have hΔsum : (∑ p : κ, Δ ⟨0, Pi.single p (z.snd p)⟩).snd q =
        ∑ p : κ, (Δ ⟨0, Pi.single p (z.snd p)⟩).snd q := by
      change sndHom (∑ p : κ, Δ ⟨0, Pi.single p (z.snd p)⟩) q =
        ∑ p : κ, sndHom (Δ ⟨0, Pi.single p (z.snd p)⟩) q
      rw [map_sum, Finset.sum_apply]
    rw [hΔsum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    exact (hπ p q (z.snd p)).symm

/-- If `S` is a finite-dimensional simple Lie algebra over an algebraically closed
characteristic-zero field `K`, `V : κ → Type*` is a finite family of nontrivial irreducible
`S`-modules none of which is isomorphic to `S` as an `S`-module, and `Δ` is a local derivation on
`SemiDirect K S (∀ k, V k)` with `∀ z, (Δ z).fst = 0`, then `Δ` is a global derivation. -/
theorem exists_derivation_of_isLocalDerivation_not_iso_self
    {K S : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [LieRing S] [LieAlgebra K S] [FiniteDimensional K S]
    (hSimple : LieAlgebra.IsSimple K S)
    {κ : Type*} [Finite κ] {V : κ → Type*}
    [∀ k, AddCommGroup (V k)] [∀ k, Module K (V k)]
    [∀ k, LieRingModule S (V k)] [∀ k, LieModule K S (V k)] [∀ k, FiniteDimensional K (V k)]
    (hIrr : ∀ k, LieModule.IsIrreducible K S (V k))
    (hNtriv : ∀ k, ¬ LieModule.IsTrivial S (V k))
    (hNotIso : ∀ k, IsEmpty (S ≃ₗ⁅K,S⁆ V k))
    {Δ : SemiDirect K S (∀ k, V k) →ₗ[K] SemiDirect K S (∀ k, V k)}
    (hΔ : IsLocalDerivation K (SemiDirect K S (∀ k, V k)) Δ)
    (hfst : ∀ z, (Δ z).fst = 0) :
    ∃ D : RightLeibnizDerivation K (SemiDirect K S (∀ k, V k)),
      (D : SemiDirect K S (∀ k, V k) →ₗ[K] SemiDirect K S (∀ k, V k)) = Δ := by
  let _ : LieAlgebra.IsSimple K S := hSimple
  have hθ : ∀ k, Subsingleton (S →ₗ⁅K,S⁆ V k) := fun k ↦ by
    let _ := hIrr k
    exact TauCeti.LieModule.subsingleton_lieModuleHom_of_isEmpty_lieModuleEquiv (hNotIso k)
  exact exists_derivation_of_isLocalDerivation_nonAdjoint_case hIrr hNtriv hθ hΔ hfst

end MainLemma23

end Papers.arxiv_2202_00305
