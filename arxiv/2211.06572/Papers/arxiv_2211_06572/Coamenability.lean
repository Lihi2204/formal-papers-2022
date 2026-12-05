module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bat-Od Battseren, "Quasi-Hermitian pair and
   co-amenability", arXiv:2211.06572, https://arxiv.org/abs/2211.06572. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_06572.CosetCStarAlgebras
public import Papers.arxiv_2211_06572.PseudoFunction
public import PaperLib.GroupTheory.Amenable.Coamenable

import PaperLib.Analysis.OperatorAlgebras.OperatorSpace.ArvesonExtension
import TauCeti.Analysis.StarAlgebra.CauchySchwarz
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.CStarAlgebra.Hom

/-!
# Co-Amenability Characterization and Hulanicki's Theorem

This module connects the Banach $*$-algebraic and $C^*$-algebraic theory of discrete group pairs
$(G, H)$ to co-amenability of $H$ in $G$:

1. Construction of the canonical morphisms
   $C^*(G:H) \twoheadrightarrow C^*(PF^*_1(G:H)) \twoheadrightarrow C^*_{\lambda_{G/H}}(G)$
   factoring the canonical coset quotient through the enveloping $C^*$-algebra of $PF^*_1(G:H)$,
   and the nested-pair embedding $PF^*_1(G:H) \hookrightarrow C^*_{\lambda_{G/H}}(G)$.
2. Self-contained proof of Hulanicki's theorem for arbitrary discrete groups via the universal GNS
   representation and finite-dimensional orthonormal compressions over Følner sets.
3. Characterization of co-amenability for pairs $(G, H)$ and the full equivalence when $H$ is normal
   in $G$.

## Axioms

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

noncomputable section

open Filter Finset Set Topology UniformSpace
open scoped ENNReal NNReal ComplexOrder InnerProductSpace symmDiff Pointwise

namespace Papers.arxiv_2211_06572

open DiscreteConvolution

/-! ## Canonical Morphisms `C^*(G:H) ↠ C^*(PF^*_1(G:H)) ↠ C^*_{λ_{G/H}}(G)` -/

section CanonicalMorphisms

variable {G : Type*} [Group G]

private theorem two_mem_pfIcc : (2 : ℝ) ∈ Set.Icc (1 : ℝ) 2 := ⟨one_le_two, le_rfl⟩

private def pfOneToBddOp (H : Subgroup G) :
    PseudoFunctionAlgebra G H 1 one_mem_pfIcc →⋆ₐ[ℂ] (L2Coset G H →L[ℂ] L2Coset G H) :=
  (pfTwoToBddOp H two_mem_pfIcc).comp (pfMap H one_mem_pfIcc two_mem_pfIcc one_le_two)

private theorem continuous_pfOneToBddOp (H : Subgroup G) : Continuous (pfOneToBddOp H) :=
  (continuous_pfTwoToBddOp H two_mem_pfIcc).comp
    (continuous_pfMap H one_mem_pfIcc two_mem_pfIcc one_le_two)

private theorem pfOneToBddOp_toPF (H : Subgroup G) (a : CosetL1Algebra G H) :
    pfOneToBddOp H (toPF H 1 one_mem_pfIcc a) = lambdaTwoQuotStar G H a := by
  simp [pfOneToBddOp]

private theorem pfOneToBddOp_mem_closure (H : Subgroup G)
    (T : PseudoFunctionAlgebra G H 1 one_mem_pfIcc) :
    pfOneToBddOp H T ∈ (lambdaTwoQuotStar G H).range.topologicalClosure := by
  refine (denseRange_toPF H 1 one_mem_pfIcc).induction_on T
    ((StarSubalgebra.isClosed_topologicalClosure _).preimage (continuous_pfOneToBddOp H))
    fun a ↦ ?_
  rw [pfOneToBddOp_toPF]
  exact StarSubalgebra.le_topologicalClosure _ ⟨a, rfl⟩

/-- The canonical contractive injective unital $*$-homomorphism with dense range from
$PF^*_1(G:H)$ into $C^*_{\lambda_{G/H}}(G)$. -/
def pfOneToReduced (H : Subgroup G) :
    PseudoFunctionAlgebra G H 1 one_mem_pfIcc →⋆ₐ[ℂ] ReducedCosetCStarAlgebra G H where
  toFun T := ⟨pfOneToBddOp H T, pfOneToBddOp_mem_closure H T⟩
  map_one' := Subtype.ext (map_one (pfOneToBddOp H))
  map_mul' x y := Subtype.ext (map_mul (pfOneToBddOp H) x y)
  map_zero' := Subtype.ext (map_zero (pfOneToBddOp H))
  map_add' x y := Subtype.ext (map_add (pfOneToBddOp H) x y)
  commutes' c := Subtype.ext ((pfOneToBddOp H).commutes c)
  map_star' x := Subtype.ext (map_star (pfOneToBddOp H) x)

private theorem subtype_pfOneToReduced (H : Subgroup G)
    (T : PseudoFunctionAlgebra G H 1 one_mem_pfIcc) :
    ReducedCosetCStarAlgebra.subtype H (pfOneToReduced H T) = pfOneToBddOp H T := by rfl

/-- Action of `pfOneToReduced` on `toPF`. -/
@[simp] theorem pfOneToReduced_toPF (H : Subgroup G) (a : CosetL1Algebra G H) :
    pfOneToReduced H (toPF H 1 one_mem_pfIcc a) = cosetL1ToReduced H a :=
  ReducedCosetCStarAlgebra.subtype_injective H <| by
    rw [subtype_pfOneToReduced, pfOneToBddOp_toPF, subtype_cosetL1ToReduced]

/-- `pfOneToReduced H` has dense range in `ReducedCosetCStarAlgebra G H`. -/
theorem denseRange_pfOneToReduced (H : Subgroup G) : DenseRange (pfOneToReduced H) := by
  refine (denseRange_cosetL1ToReduced H).mono ?_
  rintro _ ⟨a, rfl⟩
  exact ⟨toPF H 1 one_mem_pfIcc a, pfOneToReduced_toPF H a⟩

/-- `pfOneToReduced H` is norm-decreasing. -/
theorem norm_pfOneToReduced_le (H : Subgroup G)
    (T : PseudoFunctionAlgebra G H 1 one_mem_pfIcc) :
    ‖pfOneToReduced H T‖ ≤ ‖T‖ := by
  rw [← ReducedCosetCStarAlgebra.norm_subtype, subtype_pfOneToReduced, pfOneToBddOp,
    StarAlgHom.comp_apply, norm_pfTwoToBddOp]
  exact norm_pfMap_le H one_mem_pfIcc two_mem_pfIcc one_le_two T

/-- `pfOneToReduced H` is continuous. -/
theorem continuous_pfOneToReduced (H : Subgroup G) : Continuous (pfOneToReduced H) :=
  AddMonoidHomClass.continuous_of_bound (pfOneToReduced H) 1 fun T ↦ by
    simpa only [one_mul] using norm_pfOneToReduced_le H T

/-- `pfOneToReduced H` is injective. -/
theorem pfOneToReduced_injective (H : Subgroup G) : Function.Injective (pfOneToReduced H) := by
  intro T₁ T₂ h
  have h1 : pfOneToBddOp H T₁ = pfOneToBddOp H T₂ := by
    simpa only [subtype_pfOneToReduced] using
      congrArg (ReducedCosetCStarAlgebra.subtype H) h
  exact (pfMap_injective H one_mem_pfIcc two_mem_pfIcc one_le_two)
    ((isometry_pfTwoToBddOp H two_mem_pfIcc).injective h1)

/-- `(PF^*_1(G:H), C^*_{\lambda_{G/H}}(G))` is a nested pair of Banach $*$-algebras. -/
theorem isNestedPair_pfOneToReduced (H : Subgroup G) : IsNestedPair (pfOneToReduced H) :=
  ⟨continuous_pfOneToReduced H, pfOneToReduced_injective H, denseRange_pfOneToReduced H⟩

/-- The canonical quotient $*$-homomorphism $C^*(PF^*_1(G:H)) \twoheadrightarrow
C^*_{\lambda_{G/H}}(G)$. -/
def envelopingPFOneToReduced (H : Subgroup G) :
    StarAlgebra.EnvelopingCStarAlgebra (PseudoFunctionAlgebra G H 1 one_mem_pfIcc) →⋆ₐ[ℂ]
      ReducedCosetCStarAlgebra G H :=
  StarAlgebra.envelopingLiftEquiv.symm (pfOneToReduced H)

/-- `envelopingPFOneToReduced` extends `pfOneToReduced` along `toEnveloping`. -/
@[simp] theorem envelopingPFOneToReduced_toEnveloping (H : Subgroup G)
    (T : PseudoFunctionAlgebra G H 1 one_mem_pfIcc) :
    envelopingPFOneToReduced H (StarAlgebra.toEnveloping _ T) = pfOneToReduced H T :=
  StarAlgebra.envelopingLiftEquiv_symm_apply (pfOneToReduced H) T

/-- `envelopingPFOneToReduced` has dense range in `ReducedCosetCStarAlgebra G H`. -/
theorem denseRange_envelopingPFOneToReduced (H : Subgroup G) :
    DenseRange (envelopingPFOneToReduced H) := by
  refine (denseRange_pfOneToReduced H).mono ?_
  rintro _ ⟨T, rfl⟩
  exact ⟨StarAlgebra.toEnveloping _ T, envelopingPFOneToReduced_toEnveloping H T⟩

/-- The canonical homomorphism $C^*(PF^*_1(G:H)) \twoheadrightarrow C^*_{\lambda_{G/H}}(G)$ is
surjective. -/
theorem surjective_envelopingPFOneToReduced (H : Subgroup G) :
    Function.Surjective (envelopingPFOneToReduced H) :=
  CStarAlgebra.surjective_of_denseRange_starAlgHom (envelopingPFOneToReduced H)
    (denseRange_envelopingPFOneToReduced H)

/-- The canonical quotient $*$-homomorphism $C^*(G:H) \twoheadrightarrow C^*(PF^*_1(G:H))$. -/
def cosetGroupCStarToEnvelopingPFOne (H : Subgroup G) :
    CosetGroupCStarAlgebra G H →⋆ₐ[ℂ]
      StarAlgebra.EnvelopingCStarAlgebra (PseudoFunctionAlgebra G H 1 one_mem_pfIcc) :=
  StarAlgebra.envelopingLiftEquiv.symm
    ((StarAlgebra.toEnveloping _).comp (toPF H 1 one_mem_pfIcc))

/-- `cosetGroupCStarToEnvelopingPFOne` extends `toEnveloping ∘ toPF` along `toCosetGroupCStar`. -/
@[simp] theorem cosetGroupCStarToEnvelopingPFOne_toCosetGroupCStar (H : Subgroup G)
    (a : CosetL1Algebra G H) :
    cosetGroupCStarToEnvelopingPFOne H (toCosetGroupCStar H a) =
      StarAlgebra.toEnveloping _ (toPF H 1 one_mem_pfIcc a) := by
  rw [toCosetGroupCStar_eq_toEnveloping]
  exact StarAlgebra.envelopingLiftEquiv_symm_apply
    ((StarAlgebra.toEnveloping _).comp (toPF H 1 one_mem_pfIcc)) a

/-- The canonical homomorphism $C^*(G:H) \twoheadrightarrow C^*(PF^*_1(G:H))$ is surjective. -/
theorem surjective_cosetGroupCStarToEnvelopingPFOne (H : Subgroup G) :
    Function.Surjective (cosetGroupCStarToEnvelopingPFOne H) := by
  refine CStarAlgebra.surjective_of_denseRange_starAlgHom (cosetGroupCStarToEnvelopingPFOne H) ?_
  have hdr : DenseRange
      ((StarAlgebra.toEnveloping (PseudoFunctionAlgebra G H 1 one_mem_pfIcc)).comp
        (toPF H 1 one_mem_pfIcc)) :=
    StarAlgebra.denseRange_toEnveloping.comp (denseRange_toPF H 1 one_mem_pfIcc)
      (StarAlgebra.continuous_starHom _)
  refine hdr.mono ?_
  rintro _ ⟨a, rfl⟩
  exact ⟨toCosetGroupCStar H a, cosetGroupCStarToEnvelopingPFOne_toCosetGroupCStar H a⟩

/-- Factorization $C^*(G:H) \twoheadrightarrow C^*(PF^*_1(G:H)) \twoheadrightarrow
C^*_{\lambda_{G/H}}(G)$ equals `canonicalCosetQuotient H`. -/
theorem envelopingPFOneToReduced_comp_cosetGroupCStarToEnvelopingPFOne (H : Subgroup G) :
    (envelopingPFOneToReduced H).comp (cosetGroupCStarToEnvelopingPFOne H) =
      canonicalCosetQuotient H := by
  apply CosetGroupCStarAlgebra.hom_ext
  intro g
  simp [CosetGroupCStarAlgebra.coe_ofGroup]

end CanonicalMorphisms

/-! ## Hulanicki's Theorem -/

section Hulanicki

private theorem tendsto_one_sub_inv_mul_const (A : ℝ) :
    Tendsto (fun n : ℕ ↦ (1 - ((n + 2 : ℝ)⁻¹)) * A) atTop (𝓝 A) := by
  have hadd : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hadd
  have h1 : Tendsto (fun n : ℕ ↦ 1 - ((n : ℝ) + 2)⁻¹) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  simpa only [one_mul] using h1.mul_const A

private theorem le_of_forall_Ioo_one_sub_mul_le {A B : ℝ}
    (h : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, (1 - ε) * A ≤ B) : A ≤ B := by
  refine le_of_tendsto (tendsto_one_sub_inv_mul_const A) ?_
  refine Filter.Eventually.of_forall fun n ↦ h (n + 2 : ℝ)⁻¹ ⟨by positivity, ?_⟩
  have hgt : (1 : ℝ) < (n + 2 : ℝ) := by norm_cast; omega
  exact inv_lt_one_of_one_lt₀ hgt

private theorem hulanicki_norm_ofGroupAlgebra_le {Q ℋ : Type*} [Group Q]
    [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
    (hF : TauCeti.HasFoelnerSets Q)
    (π : CStarAlgebra.GroupCStarAlgebra Q →⋆ₐ[ℂ] (ℋ →L[ℂ] ℋ))
    (f : CStarAlgebra.GroupAlgebra Q) :
    ‖π (CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra Q f)‖ ≤
      ‖CStarAlgebra.leftRegularHom Q (CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra Q f)‖ := by
  classical
  let A := CStarAlgebra.GroupCStarAlgebra Q
  let U : Q → ℋ →L[ℂ] ℋ := fun g ↦ π (CStarAlgebra.GroupCStarAlgebra.ofGroup Q g)
  let Tπ : ℋ →L[ℂ] ℋ := π (CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra Q f)
  let Tlam : CStarAlgebra.L2Group Q →L[ℂ] CStarAlgebra.L2Group Q :=
    CStarAlgebra.leftRegularHom Q (CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra Q f)
  have hU_adjoint (g : Q) : (U g).adjoint = U g⁻¹ := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    change star (π (CStarAlgebra.GroupCStarAlgebra.ofGroup Q g : A)) =
      π (CStarAlgebra.GroupCStarAlgebra.ofGroup Q g⁻¹ : A)
    rw [← map_star, ← Unitary.coe_star, Unitary.star_eq_inv, ← map_inv]
  have hU_norm (g : Q) (w : ℋ) : ‖U g w‖ = ‖w‖ := by
    have hsq : ‖U g w‖ ^ 2 = ‖w‖ ^ 2 := by
      have h1 : (‖U g w‖ ^ 2 : ℝ) = RCLike.re ⟪U g w, U g w⟫_ℂ := by
        rw [inner_self_eq_norm_sq]
      have h2 : ⟪U g w, U g w⟫_ℂ = ⟪w, w⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_left, hU_adjoint]
        have hmul : U g⁻¹ * U g = 1 := by
          change π (CStarAlgebra.GroupCStarAlgebra.ofGroup Q g⁻¹ : A) *
              π (CStarAlgebra.GroupCStarAlgebra.ofGroup Q g : A) = 1
          rw [← map_mul, ← Submonoid.coe_mul, ← map_mul, inv_mul_cancel, map_one,
            OneMemClass.coe_one, map_one]
        have hact : U g⁻¹ (U g w) = w := by
          change (U g⁻¹ * U g) w = w; rw [hmul, one_apply_eq_self]
        rw [hact]
      rw [h1, h2, inner_self_eq_norm_sq]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  let S : Finset Q := f.support
  have hf_sum : f = ∑ s ∈ S, f.coeff s • CStarAlgebra.GroupAlgebra.single s 1 :=
    CStarAlgebra.GroupAlgebra.eq_sum_support_smul_single_one f
  have hTπ_sum : Tπ = ∑ s ∈ S, f.coeff s • U s := by
    change π (CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra Q f) = _
    conv_lhs => rw [hf_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [map_smul, map_smul]
    rfl
  have hTlam_sum : Tlam =
      ∑ s ∈ S, f.coeff s • (CStarAlgebra.leftRegularUnitary Q s :
        CStarAlgebra.L2Group Q →L[ℂ] CStarAlgebra.L2Group Q) := by
    change CStarAlgebra.leftRegularHom Q (CStarAlgebra.GroupCStarAlgebra.ofGroupAlgebra Q f) = _
    rw [CStarAlgebra.leftRegularHom_ofGroupAlgebra]
    conv_lhs => rw [hf_sum, map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [map_smul, CStarAlgebra.GroupAlgebra.lift_single, one_smul]
  have hU_Tπ (x : Q) (v : ℋ) :
      U x⁻¹ (Tπ v) = ∑ s ∈ S, f.coeff s • U (s⁻¹ * x)⁻¹ v := by
    rw [hTπ_sum, sum_apply, map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [smul_apply, map_smul]
    congr 1
    change (U x⁻¹ * U s) v = U (s⁻¹ * x)⁻¹ v
    have hmul : U x⁻¹ * U s = U (s⁻¹ * x)⁻¹ := by
      change π (CStarAlgebra.GroupCStarAlgebra.ofGroup Q x⁻¹ : A) *
          π (CStarAlgebra.GroupCStarAlgebra.ofGroup Q s : A) =
        π (CStarAlgebra.GroupCStarAlgebra.ofGroup Q (s⁻¹ * x)⁻¹ : A)
      rw [← map_mul, ← Submonoid.coe_mul, ← map_mul, mul_inv_rev, inv_inv]
    rw [hmul]
  change ‖Tπ‖ ≤ ‖Tlam‖
  refine ContinuousLinearMap.opNorm_le_bound Tπ (norm_nonneg Tlam) fun v ↦ ?_
  by_cases hS : S = ∅
  · have hf0 : f = 0 := by rw [hf_sum, hS, Finset.sum_empty]
    simp only [Tπ, hf0, map_zero, zero_apply, norm_zero]
    positivity
  have hS_ne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
  have hS_pos : (0 : ℝ) < #S := Nat.cast_pos.mpr hS_ne.card_pos
  refine nonneg_le_nonneg_of_sq_le_sq (by positivity) ?_
  simp only [← sq]
  rw [mul_pow]
  refine le_of_forall_Ioo_one_sub_mul_le fun ε hε ↦ ?_
  obtain ⟨F, hF_ne, hF_foelner⟩ :=
    (TauCeti.hasFoelnerSets_iff.mp hF) S (ε / #S) (div_pos hε.1 hS_pos)
  have hF_pos : (0 : ℝ) < #F := Nat.cast_pos.mpr hF_ne.card_pos
  let F₀ : Finset Q := F.filter (fun x ↦ ∀ s ∈ S, s⁻¹ * x ∈ F)
  have hFdiff_sub : F \ F₀ ⊆ S.biUnion (fun s ↦ F \ (s • F)) := by
    intro x hx
    rw [Finset.mem_sdiff, Finset.mem_filter] at hx
    push Not at hx
    obtain ⟨s, hsS, hsx⟩ := hx.2 hx.1
    refine Finset.mem_biUnion.mpr ⟨s, hsS, Finset.mem_sdiff.mpr ⟨hx.1, fun hsm ↦ ?_⟩⟩
    rw [Finset.mem_smul_finset] at hsm
    obtain ⟨y, hyF, rfl⟩ := hsm
    simp only [smul_eq_mul, inv_mul_cancel_left] at hsx
    exact hsx hyF
  have hFdiff_card : (#(F \ F₀) : ℝ) ≤ ε * #F := by
    have hc1 : (#(F \ F₀) : ℝ) ≤ ∑ s ∈ S, (#(F \ (s • F)) : ℝ) := by
      exact_mod_cast (Finset.card_le_card hFdiff_sub).trans Finset.card_biUnion_le
    have hc2 : ∑ s ∈ S, (#(F \ (s • F)) : ℝ) ≤ ∑ s ∈ S, (#((s • F) ∆ F) : ℝ) := by
      refine Finset.sum_le_sum fun s _ ↦ ?_
      exact_mod_cast Finset.card_le_card
        (fun y hy ↦ Finset.mem_symmDiff.mpr (Or.inr (Finset.mem_sdiff.mp hy)))
    have hc3 : ∑ s ∈ S, (#((s • F) ∆ F) : ℝ) ≤ ∑ _s ∈ S, (ε / #S) * #F :=
      Finset.sum_le_sum fun s hs ↦ (hF_foelner s hs).le
    have hc4 : (∑ _s ∈ S, (ε / #S) * #F) = ε * #F := by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ hS_pos.ne']
    exact hc1.trans (hc2.trans (hc3.trans_eq hc4))
  have hF₀_card : (1 - ε) * (#F : ℝ) ≤ (#F₀ : ℝ) := by
    have hsplit : (#(F \ F₀) : ℝ) + (#F₀ : ℝ) = (#F : ℝ) := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ F)
    linarith
  let W : Submodule ℂ ℋ := Submodule.span ℂ ((fun y : Q ↦ U y⁻¹ v) '' (F : Set Q))
  have : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (F.finite_toSet.image _)
  let e := stdOrthonormalBasis ℂ W
  let cF : ℝ := (#F : ℝ) ^ (-(1 / 2 : ℝ))
  have hcF_sq : cF ^ 2 = (#F : ℝ)⁻¹ := by
    dsimp only [cF]
    rw [← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul hF_pos.le]
    have h1 : (-(1 / 2 : ℝ)) * 2 = -1 := by norm_num
    rw [h1, Real.rpow_neg_one]
  let uFun : Fin (Module.finrank ℂ W) → Q → ℂ :=
    fun i x ↦ if x ∈ F then (cF : ℂ) * ⟪(e i : ℋ), U x⁻¹ v⟫_ℂ else 0
  have hu_mem : ∀ i, Memℓp (uFun i) 2 := fun i ↦
    (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr
      (summable_of_ne_finset_zero (s := F) fun x hx ↦ by simp [uFun, hx])
  let u : Fin (Module.finrank ℂ W) → CStarAlgebra.L2Group Q := fun i ↦ ⟨uFun i, hu_mem i⟩
  have hW_mem (y : Q) (hy : y ∈ F) : U y⁻¹ v ∈ W :=
    Submodule.subset_span ⟨y, hy, rfl⟩
  have hWF₀_mem (x : Q) (hx : x ∈ F₀) : U x⁻¹ (Tπ v) ∈ W := by
    rw [hU_Tπ]
    refine Submodule.sum_mem W fun s hs ↦ Submodule.smul_mem W _ ?_
    exact hW_mem (s⁻¹ * x) ((Finset.mem_filter.mp hx).2 s hs)
  have hu_norm_sum : ∑ i, ‖u i‖ ^ 2 = ‖v‖ ^ 2 := by
    have hnorm_i (i : Fin (Module.finrank ℂ W)) :
        ‖u i‖ ^ 2 = ∑ x ∈ F, (#F : ℝ)⁻¹ * ‖⟪(e i : ℋ), U x⁻¹ v⟫_ℂ‖ ^ 2 := by
      have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      have hr := lp.norm_rpow_eq_tsum hp2 (u i)
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hr
      rw [hr, tsum_eq_sum (s := F) (fun x hx ↦ by simp [u, uFun, hx])]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      change ‖uFun i x‖ ^ 2 = _
      simp only [uFun, hx, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        mul_pow, sq_abs, hcF_sq]
    simp_rw [hnorm_i]
    rw [Finset.sum_comm]
    have hinner_x (x : Q) (hx : x ∈ F) :
        ∑ i, (#F : ℝ)⁻¹ * ‖⟪(e i : ℋ), U x⁻¹ v⟫_ℂ‖ ^ 2 = (#F : ℝ)⁻¹ * ‖v‖ ^ 2 := by
      rw [← Finset.mul_sum]
      congr 1
      let wx : W := ⟨U x⁻¹ v, hW_mem x hx⟩
      have heq : ∑ i, ‖⟪(e i : ℋ), U x⁻¹ v⟫_ℂ‖ ^ 2 = ∑ i, ‖⟪e i, wx⟫_ℂ‖ ^ 2 := rfl
      rw [heq, e.sum_sq_norm_inner_right wx, ← Submodule.norm_coe]
      change ‖U x⁻¹ v‖ ^ 2 = ‖v‖ ^ 2
      rw [hU_norm]
    rw [Finset.sum_congr rfl hinner_x, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hF_pos.ne', one_mul]
  have hTlam_u (i : Fin (Module.finrank ℂ W)) (x : Q) (hx : x ∈ F₀) :
      Tlam (u i) x = (cF : ℂ) * ⟪(e i : ℋ), U x⁻¹ (Tπ v)⟫_ℂ := by
    rw [hTlam_sum, sum_apply, lp.coeFn_sum, Finset.sum_apply]
    simp only [smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      CStarAlgebra.leftRegularUnitary_apply_apply]
    have hcoeff (s : Q) (hs : s ∈ S) :
        f.coeff s * u i (s⁻¹ * x) =
          (cF : ℂ) * (f.coeff s * ⟪(e i : ℋ), U (s⁻¹ * x)⁻¹ v⟫_ℂ) := by
      have hsx : s⁻¹ * x ∈ F := (Finset.mem_filter.mp hx).2 s hs
      change f.coeff s * uFun i (s⁻¹ * x) = _
      simp only [uFun, hsx, ↓reduceIte]
      ring
    rw [Finset.sum_congr rfl hcoeff, ← Finset.mul_sum, hU_Tπ, inner_sum]
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [inner_smul_right]
  have hF₀_sum :
      (∑ i, ∑ x ∈ F₀, ‖Tlam (u i) x‖ ^ 2) = ((#F₀ : ℝ) / (#F : ℝ)) * ‖Tπ v‖ ^ 2 := by
    have hterm (i : Fin (Module.finrank ℂ W)) (x : Q) (hx : x ∈ F₀) :
        ‖Tlam (u i) x‖ ^ 2 = (#F : ℝ)⁻¹ * ‖⟪(e i : ℋ), U x⁻¹ (Tπ v)⟫_ℂ‖ ^ 2 := by
      rw [hTlam_u i x hx, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, hcF_sq]
    have heq : (∑ i, ∑ x ∈ F₀, ‖Tlam (u i) x‖ ^ 2) =
        ∑ i, ∑ x ∈ F₀, (#F : ℝ)⁻¹ * ‖⟪(e i : ℋ), U x⁻¹ (Tπ v)⟫_ℂ‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun x hx ↦ hterm i x hx
    rw [heq, Finset.sum_comm]
    have hx_sum (x : Q) (hx : x ∈ F₀) :
        ∑ i, (#F : ℝ)⁻¹ * ‖⟪(e i : ℋ), U x⁻¹ (Tπ v)⟫_ℂ‖ ^ 2 = (#F : ℝ)⁻¹ * ‖Tπ v‖ ^ 2 := by
      rw [← Finset.mul_sum]
      congr 1
      let wx : W := ⟨U x⁻¹ (Tπ v), hWF₀_mem x hx⟩
      have heq2 : ∑ i, ‖⟪(e i : ℋ), U x⁻¹ (Tπ v)⟫_ℂ‖ ^ 2 = ∑ i, ‖⟪e i, wx⟫_ℂ‖ ^ 2 := rfl
      rw [heq2, e.sum_sq_norm_inner_right wx, ← Submodule.norm_coe]
      change ‖U x⁻¹ (Tπ v)‖ ^ 2 = ‖Tπ v‖ ^ 2
      rw [hU_norm]
    rw [Finset.sum_congr rfl hx_sum, Finset.sum_const, nsmul_eq_mul]
    ring
  have hF₀_le : (1 - ε) * ‖Tπ v‖ ^ 2 ≤ ∑ i, ∑ x ∈ F₀, ‖Tlam (u i) x‖ ^ 2 := by
    rw [hF₀_sum]
    have hdiv : 1 - ε ≤ (#F₀ : ℝ) / (#F : ℝ) := (le_div_iff₀ hF_pos).mpr hF₀_card
    exact mul_le_mul_of_nonneg_right hdiv (sq_nonneg _)
  have h_upper : ∑ i, ∑ x ∈ F₀, ‖Tlam (u i) x‖ ^ 2 ≤ ‖Tlam‖ ^ 2 * ‖v‖ ^ 2 := by
    have hi_le (i : Fin (Module.finrank ℂ W)) :
        ∑ x ∈ F₀, ‖Tlam (u i) x‖ ^ 2 ≤ ‖Tlam‖ ^ 2 * ‖u i‖ ^ 2 := by
      have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      have hsumm : Summable fun x : Q ↦ ‖Tlam (u i) x‖ ^ 2 := by
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
          (lp.memℓp (Tlam (u i))).summable hp2
      have htsum : ‖Tlam (u i)‖ ^ 2 = ∑' x : Q, ‖Tlam (u i) x‖ ^ 2 := by
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
          lp.norm_rpow_eq_tsum hp2 (Tlam (u i))
      have h1 : ∑ x ∈ F₀, ‖Tlam (u i) x‖ ^ 2 ≤ ‖Tlam (u i)‖ ^ 2 := by
        rw [htsum]; exact hsumm.sum_le_tsum F₀ fun _ _ ↦ sq_nonneg _
      have h2 : ‖Tlam (u i)‖ ^ 2 ≤ ‖Tlam‖ ^ 2 * ‖u i‖ ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.le_opNorm Tlam (u i)) 2
      exact h1.trans h2
    calc ∑ i, ∑ x ∈ F₀, ‖Tlam (u i) x‖ ^ 2
        ≤ ∑ i, ‖Tlam‖ ^ 2 * ‖u i‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hi_le i
      _ = ‖Tlam‖ ^ 2 * ∑ i, ‖u i‖ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = ‖Tlam‖ ^ 2 * ‖v‖ ^ 2 := by rw [hu_norm_sum]
  exact hF₀_le.trans h_upper

/-- **Hulanicki's Theorem**: for any discrete group $Q$ admitting Følner sets, the canonical
quotient $C^*(Q) \twoheadrightarrow C^*_\lambda(Q)$ is injective (hence a $*$-isomorphism). -/
theorem hulanicki_injective_canonicalQuotient {Q : Type*} [Group Q]
    (hF : TauCeti.HasFoelnerSets Q) :
    Function.Injective (CStarAlgebra.canonicalQuotient Q) := by
  have hbound : ∀ x : CStarAlgebra.GroupCStarAlgebra Q,
      ‖x‖ ≤ ‖CStarAlgebra.canonicalQuotient Q x‖ := by
    intro x
    rw [← CStarAlgebra.ReducedGroupCStarAlgebra.norm_subtype,
      CStarAlgebra.subtype_canonicalQuotient]
    refine CStarAlgebra.GroupCStarAlgebra.denseRange_ofGroupAlgebra.induction_on x
      (isClosed_le continuous_norm
        (StarAlgebra.continuous_starHom (CStarAlgebra.leftRegularHom Q)).norm)
      fun f ↦ ?_
    rw [← StarAlgebra.norm_universalGNSRepresentation_eq_norm]
    exact hulanicki_norm_ofGroupAlgebra_le hF
      (StarAlgebra.universalGNSRepresentation (CStarAlgebra.GroupCStarAlgebra Q)) f
  rw [injective_iff_map_eq_zero]
  intro x hx
  exact norm_eq_zero.mp (le_antisymm (by simpa [hx] using hbound x) (norm_nonneg x))

end Hulanicki

/-! ## Characterization of Co-Amenability (`Proposition 3.3`) -/

section CoamenableCharacterization

variable {G : Type*} [Group G]

/-- `(i) ⇒ (ii)` of the co-amenability characterization: injectivity of
$C^*(G:H) \twoheadrightarrow C^*_{\lambda_{G/H}}(G)$ implies injectivity of
$C^*(PF^*_1(G:H)) \twoheadrightarrow C^*_{\lambda_{G/H}}(G)$. -/
theorem injective_envelopingPFOneToReduced_of_injective_canonicalCosetQuotient
    (H : Subgroup G) (h : Function.Injective (canonicalCosetQuotient H)) :
    Function.Injective (envelopingPFOneToReduced H) := by
  intro x₁ x₂ hx
  obtain ⟨y₁, rfl⟩ := surjective_cosetGroupCStarToEnvelopingPFOne H x₁
  obtain ⟨y₂, rfl⟩ := surjective_cosetGroupCStarToEnvelopingPFOne H x₂
  have hy : canonicalCosetQuotient H y₁ = canonicalCosetQuotient H y₂ := by
    rw [← envelopingPFOneToReduced_comp_cosetGroupCStarToEnvelopingPFOne H]
    exact hx
  exact congrArg (cosetGroupCStarToEnvelopingPFOne H) (h hy)

private theorem norm_lambdaLpQuot_eq_of_eq {H : Subgroup G} {r₁ r₂ : ℝ≥0∞}
    [h₁ : Fact (1 ≤ r₁)] [h₂ : Fact (1 ≤ r₂)] (h : r₁ = r₂) (a : CosetL1Algebra G H) :
    ‖lambdaLpQuot G H r₁ a‖ = ‖lambdaLpQuot G H r₂ a‖ := by
  subst h; cases Subsingleton.elim h₁ h₂; rfl

private theorem tsum_ofConv_eq_tsum_tildeCosetSum (H : Subgroup G)
    (f : MonoidLpOneAlgebra ℂ G) :
    ∑' g : G, f.ofConv g = ∑' q : G ⧸ H, tildeCosetSum H f q := by
  let e : (G ⧸ H) × H ≃ G :=
    { toFun := fun p ↦ p.1.out * (p.2 : G)
      invFun := fun g ↦
        ((g : G ⧸ H),
          ⟨(g : G ⧸ H).out⁻¹ * g, by
            have hq : (((g : G ⧸ H).out : G) : G ⧸ H) = (g : G ⧸ H) := QuotientGroup.out_eq' _
            exact QuotientGroup.eq.mp hq⟩)
      left_inv := fun ⟨q, h⟩ ↦ by
        have hq : ((q.out * (h : G) : G) : G ⧸ H) = q := by
          have h1 : ((q.out * (h : G) : G) : G ⧸ H) = (q.out : G ⧸ H) :=
            QuotientGroup.eq.mpr (by simp [mul_assoc, Subgroup.inv_mem H h.2])
          exact h1.trans (QuotientGroup.out_eq' q)
        ext
        · exact hq
        · simp only [hq, inv_mul_cancel_left]
      right_inv := fun g ↦ mul_inv_cancel_left _ _ }
  have hsum : Summable fun p : (G ⧸ H) × H ↦ f.ofConv (e p) :=
    (e.summable_iff.mpr f.summable_norm_ofConv).of_norm
  rw [← e.tsum_eq, hsum.tsum_prod' (fun q ↦ hsum.comp_injective (Prod.mk_right_injective q))]
  refine tsum_congr fun q ↦ ?_
  have hq : (q.out : G ⧸ H) = q := QuotientGroup.out_eq' q
  conv_rhs => rw [← hq, tildeCosetSum_apply_mk]
  rfl

private theorem trivialRep_isGHRepresentation (H : Subgroup G) :
    IsGHRepresentation H (1 : G →* unitary (ℂ →L[ℂ] ℂ)) := by
  intro f hf
  have hzero : ∑' g : G, f.ofConv g = 0 := by
    rw [tsum_ofConv_eq_tsum_tildeCosetSum H f]
    have hlam : lambdaLpHom G H 1 f = 0 :=
      (lambdaLpHom_eq_zero_iff_mem_cosetKernelSubmodule H 1 f).mpr hf
    have htilde : tildeCosetSum H f = 0 := by
      classical
      rw [← lambdaLpHom_one_single_one H f, hlam]
      rfl
    simp [htilde]
  refine ContinuousLinearMap.ext fun z ↦ ?_
  have hone : ‖(1 : ℂ →L[ℂ] ℂ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
  have hsn : Summable fun g : G ↦ f.ofConv g • (1 : ℂ →L[ℂ] ℂ) := by
    refine .of_norm_bounded f.summable_norm_ofConv fun g ↦ ?_
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) hone
  let ev : (ℂ →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ z
  rw [unitaryRepToL1_apply]
  change ev (∑' g : G, f.ofConv g • ((1 : G →* unitary (ℂ →L[ℂ] ℂ)) g : ℂ →L[ℂ] ℂ)) = 0
  have hrep : (fun g : G ↦ f.ofConv g • ((1 : G →* unitary (ℂ →L[ℂ] ℂ)) g : ℂ →L[ℂ] ℂ)) =
      fun g : G ↦ f.ofConv g • (1 : ℂ →L[ℂ] ℂ) := by
    ext g; simp
  rw [hrep]
  have hev := (hsn.hasSum.map ev.toAddMonoidHom ev.continuous).tsum_eq
  change ∑' g : G, ev (f.ofConv g • (1 : ℂ →L[ℂ] ℂ)) = ev (∑' g : G, f.ofConv g • (1 : ℂ →L[ℂ] ℂ))
    at hev
  rw [← hev]
  simp only [ev, ContinuousLinearMap.apply_apply, smul_apply, one_apply_eq_self, smul_eq_mul,
    tsum_mul_right, hzero, zero_mul]

private def evOneStarAlgHom : (ℂ →L[ℂ] ℂ) →⋆ₐ[ℂ] ℂ where
  toFun T := T 1
  map_one' := rfl
  map_mul' S T := by
    change S (T 1) = S 1 * T 1
    calc S (T 1) = S (T 1 • 1) := by rw [smul_eq_mul, mul_one]
      _ = T 1 • S 1 := S.map_smul _ _
      _ = S 1 * T 1 := by rw [smul_eq_mul, mul_comm]
  map_zero' := rfl
  map_add' S T := by simp
  commutes' c := by
    change (c • (1 : ℂ →L[ℂ] ℂ)) 1 = c
    simp
  map_star' T := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    calc T.adjoint 1 = ⟪(1 : ℂ), T.adjoint 1⟫_ℂ := by
          rw [RCLike.inner_apply]; simp
      _ = ⟪T 1, (1 : ℂ)⟫_ℂ := ContinuousLinearMap.adjoint_inner_right T 1 1
      _ = star (T 1) := by
          rw [RCLike.inner_apply]; simp

private def cosetAugmentationChar (H : Subgroup G) : CosetL1Algebra G H →⋆ₐ[ℂ] ℂ :=
  evOneStarAlgHom.comp (trivialRep_isGHRepresentation H).toCosetL1Hom

private theorem cosetAugmentationChar_cosetMap (H : Subgroup G)
    (f : MonoidLpOneAlgebra ℂ G) :
    cosetAugmentationChar H (cosetMap G H f) = ∑' g : G, f.ofConv g := by
  have hone : ‖(1 : ℂ →L[ℂ] ℂ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
  have hsn : Summable fun g : G ↦ f.ofConv g • (1 : ℂ →L[ℂ] ℂ) := by
    refine .of_norm_bounded f.summable_norm_ofConv fun g ↦ ?_
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) hone
  let ev : (ℂ →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)
  change ev ((trivialRep_isGHRepresentation H).toCosetL1Hom (cosetMap G H f)) = _
  rw [IsGHRepresentation.toCosetL1Hom_cosetMap, unitaryRepToL1_apply]
  have hrep : (fun g : G ↦ f.ofConv g • ((1 : G →* unitary (ℂ →L[ℂ] ℂ)) g : ℂ →L[ℂ] ℂ)) =
      fun g : G ↦ f.ofConv g • (1 : ℂ →L[ℂ] ℂ) := by
    ext g; simp
  rw [hrep]
  have hev := (hsn.hasSum.map ev.toAddMonoidHom ev.continuous).tsum_eq
  change ∑' g : G, ev (f.ofConv g • (1 : ℂ →L[ℂ] ℂ)) = ev (∑' g : G, f.ofConv g • (1 : ℂ →L[ℂ] ℂ))
    at hev
  rw [← hev]
  refine tsum_congr fun g ↦ ?_
  simp [ev]

private theorem norm_cosetAugmentationChar_le (H : Subgroup G) (a : CosetL1Algebra G H) :
    ‖cosetAugmentationChar H a‖ ≤ pfStarNorm H 1 one_mem_pfIcc a := by
  classical
  obtain ⟨f, rfl⟩ := cosetMap_surjective H a
  rw [cosetAugmentationChar_cosetMap, tsum_ofConv_eq_tsum_tildeCosetSum H f]
  have hsum : Summable fun q : G ⧸ H ↦ tildeCosetSum H f q := by
    have h1 := (lp.memℓp (tildeCosetSum H f)).summable (by simp : (0 : ℝ) < (1 : ℝ≥0∞).toReal)
    simp only [ENNReal.toReal_one, Real.rpow_one] at h1
    exact h1.of_norm
  have hnorm1 : ‖∑' q : G ⧸ H, tildeCosetSum H f q‖ ≤ ‖tildeCosetSum H f‖ := by
    have hnorm_tsum : ‖tildeCosetSum H f‖ = ∑' q : G ⧸ H, ‖tildeCosetSum H f q‖ := by
      simpa using lp.norm_eq_tsum_rpow (by simp : (0 : ℝ) < (1 : ℝ≥0∞).toReal)
        (tildeCosetSum H f)
    rw [hnorm_tsum]
    exact norm_tsum_le_tsum_norm hsum.norm
  have hnorm2 : ‖tildeCosetSum H f‖ ≤ ‖lambdaLpQuot G H 1 (cosetMap G H f)‖ := by
    rw [← lambdaLpHom_one_single_one H f, ← lambdaLpQuot_cosetMap H 1 f]
    have hδ : ‖(lp.single 1 ((1 : G) : G ⧸ H) (1 : ℂ) : LpCoset G H 1)‖ = 1 := by simp
    exact (ContinuousLinearMap.le_opNorm _ _).trans_eq (by rw [hδ, mul_one])
  have : Fact (1 ≤ pfExp 1) := ⟨one_le_pfExp one_mem_pfIcc⟩
  have : Fact (1 ≤ pfConjExp 1) := ⟨one_le_pfConjExp one_mem_pfIcc⟩
  have hnorm3 : ‖lambdaLpQuot G H 1 (cosetMap G H f)‖ ≤
      pfStarNorm H 1 one_mem_pfIcc (cosetMap G H f) := by
    rw [pfStarNorm_def, norm_lambdaLpQuot_eq_of_eq pfExp_one.symm]
    exact le_max_left _ _
  exact hnorm1.trans (hnorm2.trans hnorm3)

private def extendPFOneFun {H : Subgroup G} {B : Type*} [NormedRing B] [StarRing B]
    [NormedAlgebra ℂ B]
    (φ : CosetL1Algebra G H →⋆ₐ[ℂ] B) :
    PseudoFunctionAlgebra G H 1 one_mem_pfIcc → B :=
  (denseRange_toPF H 1 one_mem_pfIcc).extend fun y : Set.range (toPF H 1 one_mem_pfIcc) ↦
    φ y.2.choose

private theorem continuous_extendPFOneFun {H : Subgroup G} {B : Type*} [NormedRing B] [StarRing B]
    [NormedAlgebra ℂ B] [CompleteSpace B]
    (φ : CosetL1Algebra G H →⋆ₐ[ℂ] B)
    (hφ : ∀ a : CosetL1Algebra G H, ‖φ a‖ ≤ pfStarNorm H 1 one_mem_pfIcc a) :
    Continuous (extendPFOneFun φ) := by
  have hf₀_lip : LipschitzWith 1 (fun y : Set.range (toPF H 1 one_mem_pfIcc) ↦ φ y.2.choose) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [NNReal.coe_one, one_mul, dist_eq_norm, ← map_sub]
      refine (hφ _).trans_eq ?_
      rw [← norm_toPF H 1 one_mem_pfIcc, map_sub, x.2.choose_spec, y.2.choose_spec]
      exact (dist_eq_norm (x : PseudoFunctionAlgebra G H 1 one_mem_pfIcc) y).symm
  exact ((denseRange_toPF H 1 one_mem_pfIcc).uniformContinuous_extend
    hf₀_lip.uniformContinuous).continuous

private theorem extendPFOneFun_toPF {H : Subgroup G} {B : Type*} [NormedRing B] [StarRing B]
    [NormedAlgebra ℂ B]
    (φ : CosetL1Algebra G H →⋆ₐ[ℂ] B)
    (hφ : ∀ a : CosetL1Algebra G H, ‖φ a‖ ≤ pfStarNorm H 1 one_mem_pfIcc a)
    (a : CosetL1Algebra G H) :
    extendPFOneFun φ (toPF H 1 one_mem_pfIcc a) = φ a := by
  have hf₀_lip : LipschitzWith 1 (fun y : Set.range (toPF H 1 one_mem_pfIcc) ↦ φ y.2.choose) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [NNReal.coe_one, one_mul, dist_eq_norm, ← map_sub]
      refine (hφ _).trans_eq ?_
      rw [← norm_toPF H 1 one_mem_pfIcc, map_sub, x.2.choose_spec, y.2.choose_spec]
      exact (dist_eq_norm (x : PseudoFunctionAlgebra G H 1 one_mem_pfIcc) y).symm
  have heq := (denseRange_toPF H 1 one_mem_pfIcc).extend_eq hf₀_lip.continuous
    ⟨toPF H 1 one_mem_pfIcc a, ⟨a, rfl⟩⟩
  have hch : (⟨toPF H 1 one_mem_pfIcc a, ⟨a, rfl⟩⟩ :
      Set.range (toPF H 1 one_mem_pfIcc)).2.choose = a :=
    toPF_injective H 1 one_mem_pfIcc
      (⟨toPF H 1 one_mem_pfIcc a, ⟨a, rfl⟩⟩ : Set.range (toPF H 1 one_mem_pfIcc)).2.choose_spec
  exact heq.trans (congrArg φ hch)

private def extendPFOneStarHom {H : Subgroup G} {B : Type*} [NormedRing B] [StarRing B]
    [NormedAlgebra ℂ B] [CompleteSpace B] [ContinuousStar B]
    (φ : CosetL1Algebra G H →⋆ₐ[ℂ] B)
    (hφ : ∀ a : CosetL1Algebra G H, ‖φ a‖ ≤ pfStarNorm H 1 one_mem_pfIcc a) :
    PseudoFunctionAlgebra G H 1 one_mem_pfIcc →⋆ₐ[ℂ] B :=
  have hcont : Continuous (extendPFOneFun φ) := continuous_extendPFOneFun φ hφ
  have heq : ∀ a, extendPFOneFun φ (toPF H 1 one_mem_pfIcc a) = φ a := extendPFOneFun_toPF φ hφ
  have hdense := denseRange_toPF H 1 one_mem_pfIcc
  { toFun := extendPFOneFun φ
    map_one' := by rw [← map_one (toPF H 1 one_mem_pfIcc), heq, map_one]
    map_mul' := fun x y ↦ hdense.induction_on x
      (isClosed_eq (hcont.comp (continuous_mul_const y))
        (hcont.mul continuous_const)) fun a ↦
      hdense.induction_on y
        (isClosed_eq (hcont.comp (continuous_const_mul _))
          (continuous_const.mul hcont)) fun b ↦ by
        rw [← map_mul (toPF H 1 one_mem_pfIcc), heq, heq, heq, map_mul]
    map_zero' := by rw [← map_zero (toPF H 1 one_mem_pfIcc), heq, map_zero]
    map_add' := fun x y ↦ hdense.induction_on x
      (isClosed_eq (hcont.comp (continuous_add_const y))
        (hcont.add continuous_const)) fun a ↦
      hdense.induction_on y
        (isClosed_eq (hcont.comp (continuous_const_add _))
          (continuous_const.add hcont)) fun b ↦ by
        rw [← map_add (toPF H 1 one_mem_pfIcc), heq, heq, heq, map_add]
    commutes' := fun c ↦ by
      rw [← AlgHom.commutes (toPF H 1 one_mem_pfIcc).toAlgHom c]
      exact (heq _).trans (φ.commutes c)
    map_star' := fun T ↦ hdense.induction_on T
      (isClosed_eq (hcont.comp continuous_star) (continuous_star.comp hcont)) fun a ↦ by
        rw [← map_star (toPF H 1 one_mem_pfIcc) a, heq, heq, map_star] }

private theorem extendPFOneStarHom_toPF {H : Subgroup G} {B : Type*} [NormedRing B]
    [StarRing B] [NormedAlgebra ℂ B] [CompleteSpace B] [ContinuousStar B]
    (φ : CosetL1Algebra G H →⋆ₐ[ℂ] B)
    (hφ : ∀ a : CosetL1Algebra G H, ‖φ a‖ ≤ pfStarNorm H 1 one_mem_pfIcc a)
    (a : CosetL1Algebra G H) :
    extendPFOneStarHom φ hφ (toPF H 1 one_mem_pfIcc a) = φ a :=
  extendPFOneFun_toPF φ hφ a

private theorem cosetMultOpMem (H : Subgroup G) (f : lp (fun _ : G ⧸ H ↦ ℝ) ∞)
    (u : L2Coset G H) : Memℓp (fun q : G ⧸ H ↦ (f q : ℂ) * u q) 2 := by
  have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [memℓp_gen_iff hp2]
  have hsum : Summable fun q : G ⧸ H ↦ ‖f‖ ^ 2 * ‖u q‖ ^ 2 := by
    have hu := (lp.memℓp u).summable hp2
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hu
    exact hu.mul_left (‖f‖ ^ 2)
  refine Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (fun q ↦ ?_) hsum
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, Complex.norm_real, mul_pow]
  have hfq : ‖f q‖ ^ 2 ≤ ‖f‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (lp.norm_apply_le_norm ENNReal.top_ne_zero f q) 2
  exact mul_le_mul_of_nonneg_right hfq (sq_nonneg _)

private def cosetMultOpLin (H : Subgroup G) (f : lp (fun _ : G ⧸ H ↦ ℝ) ∞) :
    L2Coset G H →ₗ[ℂ] L2Coset G H where
  toFun u := ⟨fun q ↦ (f q : ℂ) * u q, cosetMultOpMem H f u⟩
  map_add' u v := by
    ext q
    change (f q : ℂ) * (u q + v q) = (f q : ℂ) * u q + (f q : ℂ) * v q
    ring
  map_smul' c u := by
    ext q
    change (f q : ℂ) * (c * u q) = c * ((f q : ℂ) * u q)
    ring

private def cosetMultOpCLM (H : Subgroup G) (f : lp (fun _ : G ⧸ H ↦ ℝ) ∞) :
    L2Coset G H →L[ℂ] L2Coset G H :=
  (cosetMultOpLin H f).mkContinuous ‖f‖ fun u ↦ by
    have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    refine nonneg_le_nonneg_of_sq_le_sq (by positivity) ?_
    simp only [← sq]
    rw [mul_pow]
    have hlhs := lp.norm_rpow_eq_tsum hp2 (cosetMultOpLin H f u)
    have hrhs := lp.norm_rpow_eq_tsum hp2 u
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hlhs hrhs
    rw [hlhs, hrhs, ← tsum_mul_left]
    have hsum_lhs : Summable fun q : G ⧸ H ↦ ‖(cosetMultOpLin H f u) q‖ ^ 2 := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
        (lp.memℓp (cosetMultOpLin H f u)).summable hp2
    have hsum_rhs : Summable fun q : G ⧸ H ↦ ‖f‖ ^ 2 * ‖u q‖ ^ 2 := by
      have hu := (lp.memℓp u).summable hp2
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hu
      exact hu.mul_left (‖f‖ ^ 2)
    refine hsum_lhs.tsum_le_tsum (fun q ↦ ?_) hsum_rhs
    change ‖(f q : ℂ) * u q‖ ^ 2 ≤ ‖f‖ ^ 2 * ‖u q‖ ^ 2
    simp only [norm_mul, Complex.norm_real, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (lp.norm_apply_le_norm ENNReal.top_ne_zero f q) 2)
      (sq_nonneg _)

private theorem cosetMultOpCLM_apply (H : Subgroup G) (f : lp (fun _ : G ⧸ H ↦ ℝ) ∞)
    (u : L2Coset G H) (q : G ⧸ H) : cosetMultOpCLM H f u q = (f q : ℂ) * u q := rfl

private def cosetMultOp (H : Subgroup G) :
    lp (fun _ : G ⧸ H ↦ ℝ) ∞ →ₗ[ℝ] (L2Coset G H →L[ℂ] L2Coset G H) where
  toFun := cosetMultOpCLM H
  map_add' f₁ f₂ := by ext u q; simp [cosetMultOpCLM_apply, add_mul]
  map_smul' c f := by ext u q; simp [cosetMultOpCLM_apply]; ring

private theorem cosetMultOp_one (H : Subgroup G) : cosetMultOp H 1 = 1 := by
  ext u q
  change (cosetMultOpCLM H 1 u) q = u q
  rw [cosetMultOpCLM_apply, lp.infty_coeFn_one]
  simp

private theorem cosetMultOp_nonneg (H : Subgroup G) {f : lp (fun _ : G ⧸ H ↦ ℝ) ∞}
    (hf : 0 ≤ f) : 0 ≤ cosetMultOp H f := by
  let gFun : G ⧸ H → ℝ := fun q ↦ √(f q)
  have hg_mem : Memℓp gFun ∞ := memℓp_infty ⟨√‖f‖, by
    rintro _ ⟨q, rfl⟩
    have hfq : ‖f q‖ ≤ ‖f‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero f q
    have hle : f q ≤ ‖f‖ := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hfq)
    simpa [gFun, Real.norm_of_nonneg (Real.sqrt_nonneg _)] using Real.sqrt_le_sqrt hle⟩
  let g : lp (fun _ : G ⧸ H ↦ ℝ) ∞ := ⟨gFun, hg_mem⟩
  have hstar : star (cosetMultOp H g) = cosetMultOp H g := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℂ fun v ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    simp only [lp.inner_eq_tsum, RCLike.inner_apply]
    refine tsum_congr fun q ↦ ?_
    change ((g q : ℂ) * v q) * star (u q) = v q * star ((g q : ℂ) * u q)
    rw [star_mul, Complex.star_def, Complex.conj_ofReal]
    ring
  have hmul : star (cosetMultOp H g) * cosetMultOp H g = cosetMultOp H f := by
    rw [hstar]
    ext u q
    change cosetMultOpCLM H g (cosetMultOpCLM H g u) q = cosetMultOpCLM H f u q
    simp only [cosetMultOpCLM_apply]
    rw [← mul_assoc, ← Complex.ofReal_mul]
    congr 2
    exact Real.mul_self_sqrt (hf q)
  rw [← hmul]
  exact star_mul_self_nonneg (cosetMultOp H g)

private theorem cosetMultOp_compRightInfty (H : Subgroup G) (g : G)
    (f : lp (fun _ : G ⧸ H ↦ ℝ) ∞) :
    cosetMultOp H (lp.compRightInfty (g⁻¹ • ·) f) =
      (lambdaTwoUnitary G H g : L2Coset G H →L[ℂ] L2Coset G H) * cosetMultOp H f *
        (lambdaTwoUnitary G H g⁻¹ : L2Coset G H →L[ℂ] L2Coset G H) := by
  ext u q
  change cosetMultOpCLM H (lp.compRightInfty (g⁻¹ • ·) f) u q =
    ((lambdaTwoUnitary G H g : L2Coset G H →L[ℂ] L2Coset G H)
      (cosetMultOpCLM H f
        ((lambdaTwoUnitary G H g⁻¹ : L2Coset G H →L[ℂ] L2Coset G H) u))) q
  rw [cosetMultOpCLM_apply, lp.compRightInfty_apply, coe_lambdaTwoUnitary, coe_lambdaTwoUnitary]
  change (f (g⁻¹ • q) : ℂ) * u q =
    (cosetLeftShift g (cosetMultOpCLM H f (cosetLeftShift g⁻¹ u))) q
  rw [cosetLeftShift_apply, cosetMultOpCLM_apply, cosetLeftShift_apply, inv_inv, smul_inv_smul]

/-- `(ii) ⇒ (iii)` of the co-amenability characterization: injectivity of
$C^*(PF^*_1(G:H)) \twoheadrightarrow C^*_{\lambda_{G/H}}(G)$ implies that $H$ is co-amenable
in $G$. -/
theorem isCoamenable_of_injective_envelopingPFOneToReduced (H : Subgroup G)
    (h : Function.Injective (envelopingPFOneToReduced H)) : H.IsCoamenable := by
  let augPF : PseudoFunctionAlgebra G H 1 one_mem_pfIcc →⋆ₐ[ℂ] ℂ :=
    extendPFOneStarHom (cosetAugmentationChar H) (norm_cosetAugmentationChar_le H)
  let augEnv : StarAlgebra.EnvelopingCStarAlgebra (PseudoFunctionAlgebra G H 1 one_mem_pfIcc) →⋆ₐ[ℂ]
      ℂ :=
    StarAlgebra.envelopingLiftEquiv.symm augPF
  let eEnv : StarAlgebra.EnvelopingCStarAlgebra (PseudoFunctionAlgebra G H 1 one_mem_pfIcc) ≃⋆ₐ[ℂ]
      ReducedCosetCStarAlgebra G H :=
    StarAlgEquiv.ofBijective (envelopingPFOneToReduced H)
      ⟨h, surjective_envelopingPFOneToReduced H⟩
  let χ : ReducedCosetCStarAlgebra G H →⋆ₐ[ℂ] ℂ := augEnv.comp eEnv.symm.toStarAlgHom
  have hχ_single (g : G) :
      χ (cosetL1ToReduced H (cosetMap G H (MonoidLpOneAlgebra.single g 1))) = 1 := by
    have he : eEnv.symm (cosetL1ToReduced H (cosetMap G H (MonoidLpOneAlgebra.single g 1))) =
        StarAlgebra.toEnveloping _
          (toPF H 1 one_mem_pfIcc (cosetMap G H (MonoidLpOneAlgebra.single g 1))) := by
      apply eEnv.injective
      change eEnv (eEnv.symm _) = eEnv _
      rw [StarAlgEquiv.apply_symm_apply]
      symm
      change envelopingPFOneToReduced H (StarAlgebra.toEnveloping _ _) = _
      rw [envelopingPFOneToReduced_toEnveloping, pfOneToReduced_toPF]
    change augEnv (eEnv.symm _) = 1
    rw [he]
    dsimp only [augEnv]
    rw [StarAlgebra.envelopingLiftEquiv_symm_apply]
    dsimp only [augPF]
    rw [extendPFOneStarHom_toPF, cosetAugmentationChar_cosetMap]
    rw [tsum_eq_single g fun y hy ↦ by simp [MonoidLpOneAlgebra.ofConv_single_of_ne _ hy]]
    simp
  let A := L2Coset G H →L[ℂ] L2Coset G H
  let S : Submodule ℂ A := (ReducedCosetCStarAlgebra.subtype H).toAlgHom.range.toSubmodule
  have hS : PaperLib.Submodule.IsOperatorSystem S :=
    (PaperLib.Submodule.isOperatorSystem_def S).mpr
      ⟨⟨1, map_one _⟩, fun _ ⟨y, hy⟩ ↦
        ⟨star y, by
          change ReducedCosetCStarAlgebra.subtype H (star y) = _
          rw [map_star]
          exact congrArg star hy⟩⟩
  let pre : S → ReducedCosetCStarAlgebra G H := fun x ↦ x.2.choose
  have hpre (x : S) : ReducedCosetCStarAlgebra.subtype H (pre x) = x.1 := x.2.choose_spec
  let φS : S →ₗ[ℂ] ℂ :=
    { toFun := fun x ↦ χ (pre x)
      map_add' := fun x₁ x₂ ↦ by
        have hadd : pre (x₁ + x₂) = pre x₁ + pre x₂ :=
          ReducedCosetCStarAlgebra.subtype_injective H <| by
            rw [hpre (x₁ + x₂), map_add, hpre x₁, hpre x₂]; rfl
        rw [hadd, map_add]
      map_smul' := fun c x ↦ by
        have hsm : pre (c • x) = c • pre x :=
          ReducedCosetCStarAlgebra.subtype_injective H <| by
            rw [hpre (c • x), map_smul, hpre x]; rfl
        rw [hsm, map_smul, smul_eq_mul]; rfl }
  have hφS_sub (y : ReducedCosetCStarAlgebra G H) :
      φS ⟨ReducedCosetCStarAlgebra.subtype H y, ⟨y, rfl⟩⟩ = χ y := by
    have heq : pre ⟨ReducedCosetCStarAlgebra.subtype H y, ⟨y, rfl⟩⟩ = y :=
      ReducedCosetCStarAlgebra.subtype_injective H (hpre _)
    change χ (pre _) = χ y
    rw [heq]
  have hφS_pos : ∀ x : S, 0 ≤ (x : A) → 0 ≤ φS x := by
    intro x hx
    have hmem_spec : χ (pre x) ∈ spectrum ℂ (pre x) := by
      intro hunit
      have h0 : χ (algebraMap ℂ (ReducedCosetCStarAlgebra G H) (χ (pre x)) - pre x) = 0 := by
        rw [map_sub, AlgHomClass.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
      obtain ⟨u, hu⟩ := hunit
      have h1 : (1 : ℂ) = 0 := by
        have := congrArg χ u.mul_inv
        rw [map_mul, map_one, hu, h0, zero_mul] at this
        exact this.symm
      exact one_ne_zero h1
    have hspec_eq : spectrum ℂ (pre x) = spectrum ℂ (x : A) := by
      have : IsClosed ((lambdaTwoQuotStar G H).range.topologicalClosure : Set A) :=
        StarSubalgebra.isClosed_topologicalClosure _
      have hs : spectrum ℂ (pre x) = spectrum ℂ (ReducedCosetCStarAlgebra.subtype H (pre x)) :=
        StarSubalgebra.spectrum_eq (a := pre x)
      rwa [hpre x] at hs
    rw [hspec_eq] at hmem_spec
    exact spectrum_nonneg_of_nonneg hx hmem_spec
  obtain ⟨σ, hσ_pos, hσ_ext⟩ :=
    PaperLib.Submodule.exists_positive_extension_of_isOperatorSystem S hS φS hφS_pos
  have hσ_one : σ 1 = 1 := by
    have h1 : (1 : A) = ReducedCosetCStarAlgebra.subtype H 1 := (map_one _).symm
    change σ (⟨ReducedCosetCStarAlgebra.subtype H 1, ⟨1, rfl⟩⟩ : S) = 1
    rw [hσ_ext, hφS_sub, map_one]
  have hσ_unitary (g : G) : σ (lambdaTwoUnitary G H g : A) = 1 := by
    let y : ReducedCosetCStarAlgebra G H :=
      cosetL1ToReduced H (cosetMap G H (MonoidLpOneAlgebra.single g 1))
    have hyA : ReducedCosetCStarAlgebra.subtype H y = (lambdaTwoUnitary G H g : A) := by
      rw [subtype_cosetL1ToReduced, lambdaTwoQuotStar_apply, lambdaLpQuot_cosetMap,
        lambdaLpHom_single, one_smul]
      ext u q
      simp [coe_lambdaTwoUnitary]
    have hext := hσ_ext ⟨ReducedCosetCStarAlgebra.subtype H y, ⟨y, rfl⟩⟩
    rw [hφS_sub, hχ_single g] at hext
    simpa only [hyA] using hext
  have hσ_sq (x : A) : 0 ≤ σ (star x * x) := hσ_pos _ (star_mul_self_nonneg x)
  have hσ_inv (g : G) (T : A) :
      σ ((lambdaTwoUnitary G H g : A) * T * (lambdaTwoUnitary G H g⁻¹ : A)) = σ T := by
    let u : A := (lambdaTwoUnitary G H g : A)
    have hsu : star u = (lambdaTwoUnitary G H g⁻¹ : A) := by
      change ((star (lambdaTwoUnitary G H g) : unitary A) : A) =
        ((lambdaTwoUnitary G H g⁻¹ : unitary A) : A)
      rw [Unitary.star_eq_inv, ← map_inv]
    have hσu : σ u = 1 := hσ_unitary g
    have hσsu : σ (star u) = 1 := by rw [hsu]; exact hσ_unitary g⁻¹
    have husu : u * star u = 1 := Unitary.coe_mul_star_self (lambdaTwoUnitary G H g)
    have hq_left : σ.toLinearMap (star (star u - 1) * (star u - 1)) = 0 := by
      have hmul : star (star u - 1) * (star u - 1) = (1 : A) - u - star u + 1 := by
        rw [star_sub, star_star, star_one]
        calc (u - 1) * (star u - 1)
            = u * star u - u - star u + 1 := by noncomm_ring
          _ = (1 : A) - u - star u + 1 := by rw [husu]
      change σ (star (star u - 1) * (star u - 1)) = 0
      rw [hmul, map_add, map_sub, map_sub, hσ_one, hσu, hσsu]
      ring
    have hleft (B : A) : σ ((u - 1) * B) = 0 := by
      have hcs := σ.toLinearMap.norm_map_star_mul_sq_le hσ_sq (star u - 1) B
      rw [hq_left, norm_zero, zero_mul, star_sub, star_star, star_one] at hcs
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _)))
    have hright (B : A) : σ (B * (star u - 1)) = 0 := by
      have hcs := σ.toLinearMap.norm_map_star_mul_sq_le hσ_sq (star B) (star u - 1)
      rw [hq_left, norm_zero, mul_zero, star_star] at hcs
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _)))
    have h1 : σ (u * (T * star u)) = σ (T * star u) := by
      have hl := hleft (T * star u)
      rw [sub_mul, one_mul, map_sub, sub_eq_zero] at hl
      exact hl
    have h2 : σ (T * star u) = σ T := by
      have hr := hright T
      rw [mul_sub, mul_one, map_sub, sub_eq_zero] at hr
      exact hr
    change σ (u * T * (lambdaTwoUnitary G H g⁻¹ : A)) = σ T
    rw [← hsu, mul_assoc, h1, h2]
  let mLin : lp (fun _ : G ⧸ H ↦ ℝ) ∞ →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ (σ (cosetMultOp H f)).re
      map_add' := fun f₁ f₂ ↦ by simp only [map_add, Complex.add_re]
      map_smul' := fun c f ↦ by
        change (σ (cosetMultOp H (c • f))).re = c * (σ (cosetMultOp H f)).re
        have hsm : cosetMultOp H (c • f) = (c : ℂ) • cosetMultOp H f := by
          rw [LinearMap.map_smul]; rfl
        rw [hsm, map_smul, smul_eq_mul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] }
  let m : lp (fun _ : G ⧸ H ↦ ℝ) ∞ →ₚ[ℝ] ℝ :=
    { toLinearMap := mLin
      monotone' := fun f₁ f₂ hf ↦ by
        have hdiff : 0 ≤ f₂ - f₁ := sub_nonneg.mpr hf
        have hpos : 0 ≤ σ (cosetMultOp H (f₂ - f₁)) := hσ_pos _ (cosetMultOp_nonneg H hdiff)
        have hre : 0 ≤ (σ (cosetMultOp H (f₂ - f₁))).re := (Complex.le_def.mp hpos).1
        simpa only [mLin, LinearMap.coe_mk, AddHom.coe_mk, map_sub, Complex.sub_re,
          sub_nonneg] using hre }
  have hm1 : m 1 = 1 := by
    change (σ (cosetMultOp H 1)).re = 1
    rw [cosetMultOp_one, hσ_one, Complex.one_re]
  have hminv (g : G) (f : lp (fun _ : G ⧸ H ↦ ℝ) ∞) :
      m (lp.compRightInfty (g⁻¹ • ·) f) = m f := by
    change (σ (cosetMultOp H (lp.compRightInfty (g⁻¹ • ·) f))).re = (σ (cosetMultOp H f)).re
    rw [cosetMultOp_compRightInfty, hσ_inv]
  exact Subgroup.isCoamenable_iff.mpr
    (MulAction.isAmenable_iff_exists_positiveLinearMap.mpr ⟨m, hm1, hminv⟩)

/-- `(iii) ⇒ (i)` of the co-amenability characterization when $H$ is normal in $G$:
co-amenability of $H$ implies injectivity of
$C^*(G:H) \twoheadrightarrow C^*_{\lambda_{G/H}}(G)$. -/
theorem injective_canonicalCosetQuotient_of_isCoamenable_normal (H : Subgroup G) [H.Normal]
    (h : H.IsCoamenable) : Function.Injective (canonicalCosetQuotient H) :=
  (injective_canonicalCosetQuotient_iff_normal H).mpr
    (hulanicki_injective_canonicalQuotient
      ((Subgroup.isCoamenable_normal_iff_hasFoelnerSets H).mp h))

/-- Characterization of co-amenability for general subgroups $H \le G$:
`(i) ⇒ (ii) ⇒ (iii)`. -/
theorem prop_char_coamenable (H : Subgroup G) :
    (Function.Injective (canonicalCosetQuotient H) →
      Function.Injective (envelopingPFOneToReduced H)) ∧
    (Function.Injective (envelopingPFOneToReduced H) → H.IsCoamenable) :=
  ⟨injective_envelopingPFOneToReduced_of_injective_canonicalCosetQuotient H,
    isCoamenable_of_injective_envelopingPFOneToReduced H⟩

/-- Three-way characterization of co-amenability when $H$ is normal in $G$. -/
theorem tfae_char_coamenable_normal (H : Subgroup G) [H.Normal] :
    List.TFAE
      [Function.Injective (canonicalCosetQuotient H),
       Function.Injective (envelopingPFOneToReduced H),
       H.IsCoamenable] := by
  tfae_have 1 → 2 := injective_envelopingPFOneToReduced_of_injective_canonicalCosetQuotient H
  tfae_have 2 → 3 := isCoamenable_of_injective_envelopingPFOneToReduced H
  tfae_have 3 → 1 := injective_canonicalCosetQuotient_of_isCoamenable_normal H
  tfae_finish

end CoamenableCharacterization

end Papers.arxiv_2211_06572

end
