module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Abigail Hickok, "Persistence Diagram Bundles: A
Multidimensional Generalization of Vineyards", arXiv:2210.05124 (v2),
https://arxiv.org/abs/2210.05124. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Papers.arxiv_2210_05124.Defs
public import Papers.arxiv_2210_05124.OrderStrata
public import Papers.arxiv_2210_05124.ReducedIntersections
public import Papers.arxiv_2210_05124.SimplexPairing

import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Papers.arxiv_2210_05124.LocalFlattening
import Papers.arxiv_2210_05124.SubmanifoldTransversality
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Topology

/-!
# Generic Base-Space Stratifications, Frontier Axiom, and Boundary Orders

Formalization of Section 4.2 and Appendix A.2 of Abigail Hickok, *Persistence Diagram Bundles: A
Multidimensional
Generalization of Vineyards* (`arXiv:2210.05124v2`), together with compact finiteness, proved under
standard Lean axioms. (Concrete `S^1` stratification witness and statement-refinement
counterexamples live in `StratificationExamples`.)

## Main declarations
- `Papers.arxiv_2210_05124.boundaryOrders`,
  `Papers.arxiv_2210_05124.boundaryOrders_def`,
  `Papers.arxiv_2210_05124.mem_boundaryOrders_iff`,
  `Papers.arxiv_2210_05124.closure_orderLocus_sdiff_eq_biUnion`.
- `Papers.arxiv_2210_05124.frontier_genericStrata`,
  `Papers.arxiv_2210_05124.genericManifoldStratification`,
  `Papers.arxiv_2210_05124.finite_strata_of_compactSpace`,
  `Papers.arxiv_2210_05124.stratification_of_isOrderStrataRegular`,
  `Papers.arxiv_2210_05124.thm_stratified`.

## Source correspondence (`theory.tex`)
- `\label{lem:Zboundary}`: `boundaryOrders`, `closure_orderLocus_sdiff_eq_biUnion`.
- `\label{lem:frontier}`: `frontier_genericStrata`.
- `\label{thm:stratified}`: `genericManifoldStratification`, `finite_strata_of_compactSpace`,
  `stratification_of_isOrderStrataRegular`, `thm_stratified`.

## Formalization notes
Refined boundary codimension conditions (`\ell = 0` and `m > n`) via `IsCodimensionProper`
and added `IsStrictWeakOrder` on `prec₀` in Lemma A.8; explicit
counterexamples appear in `StratificationErrata`, `StratificationErrataTwo`, and
`Papers/arxiv_2210_05124/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2210_05124

open Filter Function MeasureTheory Module Set Topology
open scoped ContDiff Manifold MeasureTheory Topology

/-! ### 1. Boundary Orders and Closure Boundary of Order Loci -/

section BoundaryOrders

variable {V : Type*}

/-- The set `O` of strict partial orders `prec` on `Face K` lying in the boundary of `prec₀`:
every strict `prec₀`-relation between distinct simplices either persists or collapses to
incomparability, every `prec₀`-incomparability persists, and `prec ≠ prec₀`. -/
def boundaryOrders (K : PreAbstractSimplicialComplex V)
    (prec₀ : TauCeti.SetLike.Face K → TauCeti.SetLike.Face K → Prop) :
    Set (TauCeti.SetLike.Face K → TauCeti.SetLike.Face K → Prop) :=
  {prec | IsStrictOrder (TauCeti.SetLike.Face K) prec ∧
    (∀ σ τ, σ ≠ τ → prec₀ σ τ → prec σ τ ∨ (¬ prec σ τ ∧ ¬ prec τ σ)) ∧
    (∀ σ τ, ¬ prec₀ σ τ → ¬ prec₀ τ σ → ¬ prec σ τ ∧ ¬ prec τ σ) ∧
    prec ≠ prec₀}

/-- Unfolding characterization of `boundaryOrders`. -/
theorem boundaryOrders_def (K : PreAbstractSimplicialComplex V)
    (prec₀ : TauCeti.SetLike.Face K → TauCeti.SetLike.Face K → Prop) :
    boundaryOrders K prec₀ =
      {prec | IsStrictOrder (TauCeti.SetLike.Face K) prec ∧
        (∀ σ τ, σ ≠ τ → prec₀ σ τ → prec σ τ ∨ (¬ prec σ τ ∧ ¬ prec τ σ)) ∧
        (∀ σ τ, ¬ prec₀ σ τ → ¬ prec₀ τ σ → ¬ prec σ τ ∧ ¬ prec τ σ) ∧
        prec ≠ prec₀} := by
  rfl

/-- Membership characterization for `boundaryOrders`. -/
@[simp, grind =]
theorem mem_boundaryOrders_iff {K : PreAbstractSimplicialComplex V}
    {prec₀ prec : TauCeti.SetLike.Face K → TauCeti.SetLike.Face K → Prop} :
    prec ∈ boundaryOrders K prec₀ ↔
      IsStrictOrder (TauCeti.SetLike.Face K) prec ∧
        (∀ σ τ, σ ≠ τ → prec₀ σ τ → prec σ τ ∨ (¬ prec σ τ ∧ ¬ prec τ σ)) ∧
        (∀ σ τ, ¬ prec₀ σ τ → ¬ prec₀ τ σ → ¬ prec σ τ ∧ ¬ prec τ σ) ∧
        prec ≠ prec₀ := by
  exact Iff.rfl

private noncomputable def strictWeakScore {N : ℕ} {K : PreAbstractSimplicialComplex V}
    (idx₀ : TauCeti.SetLike.Face K ≃ Fin N)
    (prec₀ : TauCeti.SetLike.Face K → TauCeti.SetLike.Face K → Prop)
    (σ : TauCeti.SetLike.Face K) : ℝ := by
  classical exact ((Finset.univ.filter fun k : Fin N ↦ prec₀ (idx₀.symm k) σ).card : ℝ)

private theorem strictWeakScore_props {N : ℕ} {K : PreAbstractSimplicialComplex V}
    (idx₀ : TauCeti.SetLike.Face K ≃ Fin N)
    {prec₀ : TauCeti.SetLike.Face K → TauCeti.SetLike.Face K → Prop}
    (hsw₀ : IsStrictWeakOrder (TauCeti.SetLike.Face K) prec₀)
    (σ τ : TauCeti.SetLike.Face K) :
    (prec₀ σ τ → strictWeakScore idx₀ prec₀ σ < strictWeakScore idx₀ prec₀ τ) ∧
      (¬ prec₀ σ τ → ¬ prec₀ τ σ →
        strictWeakScore idx₀ prec₀ σ = strictWeakScore idx₀ prec₀ τ) := by
  classical
  let A := Finset.univ.filter fun k : Fin N ↦ prec₀ (idx₀.symm k) σ
  let B := Finset.univ.filter fun k : Fin N ↦ prec₀ (idx₀.symm k) τ
  have hlt : prec₀ σ τ → A.card < B.card := fun hστ ↦ by
    refine Finset.card_lt_card ⟨fun k hk ↦ ?_, ?_⟩
    · rw [Finset.mem_filter] at hk ⊢
      exact ⟨Finset.mem_univ k, hsw₀.trans _ σ τ hk.2 hστ⟩
    · rw [Finset.not_subset]
      refine ⟨idx₀ σ, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using hστ⟩, ?_⟩
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
      exact hsw₀.irrefl σ
  have heq : ¬ prec₀ σ τ → ¬ prec₀ τ σ → A = B := fun h1 h2 ↦ by
    ext k
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hkσ ↦ by_contra fun hkτ ↦ ?_, fun hkτ ↦ by_contra fun hkσ ↦ ?_⟩
    · have hτk : ¬ prec₀ τ (idx₀.symm k) := fun h ↦ h2 (hsw₀.trans _ _ _ h hkσ)
      exact (hsw₀.incomp_trans (idx₀.symm k) τ σ ⟨hkτ, hτk⟩ ⟨h2, h1⟩).1 hkσ
    · have hσk : ¬ prec₀ σ (idx₀.symm k) := fun h ↦ h1 (hsw₀.trans _ _ _ h hkτ)
      exact (hsw₀.incomp_trans (idx₀.symm k) σ τ ⟨hkσ, hσk⟩ ⟨h1, h2⟩).1 hkτ
  exact ⟨fun h ↦ by simpa only [strictWeakScore, Nat.cast_lt] using hlt h,
    fun h1 h2 ↦ by
      simpa only [strictWeakScore] using congrArg Nat.cast (congrArg Finset.card (heq h1 h2))⟩

private theorem exists_descending_reduced_pairs_of_eq {N : ℕ} (val : Fin N → ℝ) :
    ∃ (m : ℕ) (i' j' : Fin m → Fin N),
      IsMReducedTuple i' j' ∧
      (∀ r : Fin m, val (i' r) = val (j' r)) ∧
      (∀ x : Fin N → ℝ, (∀ r : Fin m, x (i' r) = x (j' r)) →
        ∀ k₁ k₂ : Fin N, val k₁ = val k₂ → x k₁ = x k₂) := by
  classical
  let upperSet : Finset (Fin N) :=
    Finset.univ.filter fun k : Fin N ↦ ∃ j : Fin N, j < k ∧ val j = val k
  let m := upperSet.card
  let e : Fin m ≃o upperSet := upperSet.orderIsoOfFin rfl
  let i' : Fin m → Fin N := fun r ↦ (e (Fin.rev r)).1
  let lowerCandidates : Fin m → Finset (Fin N) := fun r ↦
    Finset.univ.filter fun j : Fin N ↦ j < i' r ∧ val j = val (i' r)
  have hlower_ne : ∀ r : Fin m, (lowerCandidates r).Nonempty := fun r ↦ by
    obtain ⟨j, hj_lt, hj_eq⟩ := (Finset.mem_filter.1 (e (Fin.rev r)).2).2
    exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, hj_lt, hj_eq⟩⟩
  let j' : Fin m → Fin N := fun r ↦ (lowerCandidates r).max' (hlower_ne r)
  have hred : IsMReducedTuple i' j' := by
    refine ⟨fun r s hrs ↦ ?_, fun r ↦ ?_⟩
    · exact e.strictMono (Fin.rev_lt_rev.2 hrs)
    · exact (Finset.mem_filter.1 (Finset.max'_mem _ (hlower_ne r))).2.1
  have hval : ∀ r : Fin m, val (i' r) = val (j' r) := fun r ↦
    (Finset.mem_filter.1 (Finset.max'_mem _ (hlower_ne r))).2.2.symm
  have hker : ∀ x : Fin N → ℝ, (∀ r : Fin m, x (i' r) = x (j' r)) →
      ∀ k₁ k₂ : Fin N, val k₁ = val k₂ → x k₁ = x k₂ := by
    intro x hx
    have hlt_aux : ∀ n : ℕ, ∀ k₁ k₂ : Fin N, k₁.1 ≤ n → k₂ < k₁ → val k₂ = val k₁ →
        x k₁ = x k₂ := by
      intro n
      induction n with
      | zero =>
        intro k₁ k₂ hk₁ hlt _
        have : k₂.1 < k₁.1 := hlt
        omega
      | succ n ih =>
        intro k₁ k₂ hk₁ hlt hveq
        have hk₁_upper : k₁ ∈ upperSet :=
          Finset.mem_filter.2 ⟨Finset.mem_univ k₁, k₂, hlt, hveq⟩
        let t : Fin m := e.symm ⟨k₁, hk₁_upper⟩
        let r : Fin m := Fin.rev t
        have hir : i' r = k₁ := by
          simp only [i', r, Fin.rev_rev, t, OrderIso.apply_symm_apply]
        let k_mid : Fin N := j' r
        have hkmid_mem : k_mid ∈ lowerCandidates r := Finset.max'_mem _ (hlower_ne r)
        have hkmid_lt : k_mid < k₁ := hir ▸ (Finset.mem_filter.1 hkmid_mem).2.1
        have hkmid_val : val k_mid = val k₁ := hir ▸ (Finset.mem_filter.1 hkmid_mem).2.2
        have hk₂_mem : k₂ ∈ lowerCandidates r :=
          Finset.mem_filter.2 ⟨Finset.mem_univ k₂, hir ▸ hlt, hir ▸ hveq⟩
        have hk₂_le : k₂ ≤ k_mid := Finset.le_max' (lowerCandidates r) k₂ hk₂_mem
        have hx_step : x k₁ = x k_mid := hir ▸ hx r
        rcases eq_or_lt_of_le hk₂_le with rfl | hk₂_lt
        · exact hx_step
        · have hkmid_le : k_mid.1 ≤ n := by
            have : k_mid.1 < k₁.1 := hkmid_lt
            omega
          exact hx_step.trans (ih k_mid k₂ hkmid_le hk₂_lt (hveq.trans hkmid_val.symm))
    intro k₁ k₂ hveq
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · exact (hlt_aux k₂.1 k₂ k₁ le_rfl hlt hveq).symm
    · rfl
    · exact hlt_aux k₁.1 k₁ k₂ le_rfl hgt hveq.symm
  exact ⟨m, i', j', hred, hval, hker⟩

section ClosureOrderLocus

variable {E H B V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace B]
  [ChartedSpace H B] [IsManifold I ∞ B] {N : ℕ} {K : PreAbstractSimplicialComplex V}

private theorem surjective_mfderiv_pairDiff_of_isMReducedTuple
    (idx₀ : TauCeti.SetLike.Face K ≃ Fin N) {f : Finset V → B → ℝ} (hf : IsSmoothFiltration I K f)
    {a : Fin N → ℝ} (hreg : IsOrderStrataRegular I idx₀ f a) {m : ℕ} {i' j' : Fin m → Fin N}
    (hred' : IsMReducedTuple i' j') {p : B}
    (hp_inter : p ∈ ⋂ r : Fin m, perturbedCoincidenceLocus idx₀ f a (i' r) (j' r)) :
    m ≤ Module.finrank ℝ E ∧
      Surjective (mfderiv I 𝓘(ℝ, Fin m → ℝ)
        (fun q r ↦ perturbedFiltration idx₀ f a (idx₀.symm (j' r)).1 q -
          perturbedFiltration idx₀ f a (idx₀.symm (i' r)).1 q) p) := by
  let n := Module.finrank ℝ E
  let fa : Fin N → B → ℝ := fun k q ↦ perturbedFiltration idx₀ f a (idx₀.symm k).1 q
  have hfa_smooth : ∀ k : Fin N, ContMDiff I 𝓘(ℝ) ∞ (fa k) := fun k ↦
    isSmoothFiltration_perturbedFiltration idx₀ hf a _ (idx₀.symm k).2
  let u : B → (Fin m → ℝ) := fun q r ↦ fa (j' r) q - fa (i' r) q
  have hu_smooth : ContMDiff I 𝓘(ℝ, Fin m → ℝ) ∞ u := contMDiff_pi_module_iff.2 fun r ↦
    (contDiff_fst.sub contDiff_snd).contMDiff.comp
      ((hfa_smooth (j' r)).prodMk_space (hfa_smooth (i' r)))
  have hmn : m ≤ n := le_of_not_gt fun hlt ↦ (Set.eq_empty_iff_forall_notMem.1
    ((isCodimensionProper_iff.1 hreg.codimensionProper).2 m hlt _ ⟨i', j', hred', rfl⟩) p)
    hp_inter
  refine ⟨hmn, ?_⟩
  by_cases hm0 : m = 0
  · subst hm0; intro _; exact ⟨0, funext fun r ↦ r.elim0⟩
  · have hsub : Manifold.IsEmbeddedSubmanifold I ∞ (n - m)
        (⋂ r, perturbedCoincidenceLocus idx₀ f a (i' r) (j' r)) :=
      (isCodimensionProper_iff.1 hreg.codimensionProper).1 (n - m) (by omega) _
        (by rw [show n - (n - m) = m by omega]; exact ⟨i', j', hred', rfl⟩)
    have hfin_tan := hsub.finrank_submanifoldTangentSubspace (by simp : (1 : ℕ∞ω) ≤ ∞) hp_inter
    have hker_eq : LinearMap.ker (mfderiv I 𝓘(ℝ, Fin m → ℝ) u p).toLinearMap =
        Manifold.submanifoldTangentSubspace I
          (⋂ r, perturbedCoincidenceLocus idx₀ f a (i' r) (j' r)) p := by
      rw [hreg.submanifoldTangentSubspace_iInter i' j' hp_inter]
      have hu_mdiff := (hu_smooth p).mdifferentiableAt (by simp)
      have hcoord (r : Fin m) :
          Manifold.submanifoldTangentSubspace I
              (perturbedCoincidenceLocus idx₀ f a (i' r) (j' r)) p =
            LinearMap.ker (mfderiv I 𝓘(ℝ) (fun q ↦ u q r) p).toLinearMap := by
        have hpre_r : (fun q ↦ u q r) ⁻¹' {0} =
            perturbedCoincidenceLocus idx₀ f a (i' r) (j' r) := by
          ext q; simp only [u, mem_preimage, mem_singleton_iff,
            mem_perturbedCoincidenceLocus_iff, fa]
          rw [sub_eq_zero, eq_comm]
        rw [← hpre_r]
        exact Manifold.submanifoldTangentSubspace_preimage_regularValue (by simp)
          ((contDiff_fst.sub contDiff_snd).contMDiff.comp
            ((hfa_smooth (j' r)).prodMk_space (hfa_smooth (i' r))))
          BoundarylessManifold.isInteriorPoint
          ((isTransverseSubmanifolds_functionGraph_iff (hfa_smooth (j' r))
            (hfa_smooth (i' r))).1 (hreg.isTransverseSubmanifolds (hred'.2 r).ne))
          (hpre_r.symm ▸ mem_iInter.1 hp_inter r)
      simp_rw [hcoord]; ext v
      simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Submodule.mem_iInf]
      refine ⟨fun hv r ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) (u p r)).injective ?_,
        fun hv ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) (u p)).injective ?_⟩
      · have hv0 : mvfderiv I u p v = 0 := by rw [mvfderiv_apply_eq_mfderiv_apply, hv]; rfl
        rw [map_zero, NormedSpace.fromTangentSpace_apply, ← mvfderiv_apply_eq_mfderiv_apply,
          TauCeti.mvfderiv_apply hu_mdiff r, ContinuousLinearMap.comp_apply, hv0, map_zero]
      · rw [map_zero, NormedSpace.fromTangentSpace_apply, ← mvfderiv_apply_eq_mfderiv_apply]
        ext r; have hr' : mvfderiv I (fun q ↦ u q r) p v = 0 := by
          rw [mvfderiv_apply_eq_mfderiv_apply, hv r]; rfl
        rwa [TauCeti.mvfderiv_apply hu_mdiff r, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.proj_apply] at hr'
    have hrn :=
      LinearMap.finrank_range_add_finrank_ker (mfderiv I 𝓘(ℝ, Fin m → ℝ) u p).toLinearMap
    rw [hker_eq, hfin_tan, show Module.finrank ℝ (TangentSpace I p) = n from rfl] at hrn
    have hrange_eq : LinearMap.range (mfderiv I 𝓘(ℝ, Fin m → ℝ) u p).toLinearMap = ⊤ :=
      Submodule.eq_top_of_finrank_eq
        (by rw [show Module.finrank ℝ (TangentSpace 𝓘(ℝ, Fin m → ℝ) (u p)) = m from
          Module.finrank_fin_fun ℝ]; omega)
    exact LinearMap.range_eq_top.1 hrange_eq

/-- **Boundary Orders Lemma:** under `IsSmoothFiltration`,
`IsOrderStrataRegular`, and `IsStrictWeakOrder` on `prec₀`, the topological boundary
`closure (orderLocus idx₀ f a prec₀) \ orderLocus idx₀ f a prec₀` equals the union of
`orderLocus idx₀ f a prec` over `prec ∈ boundaryOrders K prec₀`. -/
theorem closure_orderLocus_sdiff_eq_biUnion
    (idx₀ : TauCeti.SetLike.Face K ≃ Fin N) {f : Finset V → B → ℝ} (hf : IsSmoothFiltration I K f)
    {a : Fin N → ℝ} (hreg : IsOrderStrataRegular I idx₀ f a)
    {prec₀ : TauCeti.SetLike.Face K → TauCeti.SetLike.Face K → Prop}
    (hsw₀ : IsStrictWeakOrder (TauCeti.SetLike.Face K) prec₀) :
    closure (orderLocus idx₀ f a prec₀) \ orderLocus idx₀ f a prec₀ =
      ⋃ prec ∈ boundaryOrders K prec₀, orderLocus idx₀ f a prec := by
  classical
  let fa : Fin N → B → ℝ := fun k q ↦ perturbedFiltration idx₀ f a (idx₀.symm k).1 q
  have hfa_cont : ∀ k : Fin N, Continuous (fa k) := fun k ↦
    isContinuousFiltration_perturbedFiltration idx₀ hf.isContinuousFiltration a _ (idx₀.symm k).2
  have hfa_smooth : ∀ k : Fin N, ContMDiff I 𝓘(ℝ) ∞ (fa k) := fun k ↦
    isSmoothFiltration_perturbedFiltration idx₀ hf a _ (idx₀.symm k).2
  refine Set.Subset.antisymm ?_ ?_
  · rintro p ⟨hp_cl, hp_not⟩
    let prec := simplexOrder K (fun σ ↦ perturbedFiltration idx₀ f a σ p)
    refine Set.mem_biUnion ⟨(isStrictWeakOrder_simplexOrder K _).toIsStrictOrder,
      fun σ τ hne hστ ↦ ?_, fun σ τ h1 h2 ↦ ?_, fun hEq ↦ hp_not (mem_orderLocus_iff.2 hEq)⟩
      (mem_orderLocus_iff.2 rfl)
    · have hsub_le : orderLocus idx₀ f a prec₀ ⊆
          {q : B | perturbedFiltration idx₀ f a σ.1 q ≤ perturbedFiltration idx₀ f a τ.1 q} :=
        fun q hq ↦ ((mem_orderLocus_iff_lt_and_eq.1 hq).1 σ τ hστ).le
      have hclosed_le : IsClosed
          {q : B | perturbedFiltration idx₀ f a σ.1 q ≤ perturbedFiltration idx₀ f a τ.1 q} :=
        isClosed_le
          (isContinuousFiltration_perturbedFiltration idx₀ hf.isContinuousFiltration a _ σ.2)
          (isContinuousFiltration_perturbedFiltration idx₀ hf.isContinuousFiltration a _ τ.2)
      have hp_le : perturbedFiltration idx₀ f a σ.1 p ≤ perturbedFiltration idx₀ f a τ.1 p :=
        closure_minimal hsub_le hclosed_le hp_cl
      rcases lt_or_eq_of_le hp_le with hlt | heq
      · exact Or.inl ((simplexOrder_iff).2 hlt)
      · exact Or.inr ⟨by simp [heq], by simp [heq]⟩
    · have hsub_eq : orderLocus idx₀ f a prec₀ ⊆
          {q : B | perturbedFiltration idx₀ f a σ.1 q = perturbedFiltration idx₀ f a τ.1 q} :=
        fun q hq ↦ (mem_orderLocus_iff_lt_and_eq.1 hq).2 σ τ h1 h2
      have hclosed_eq : IsClosed
          {q : B | perturbedFiltration idx₀ f a σ.1 q = perturbedFiltration idx₀ f a τ.1 q} :=
        isClosed_eq
          (isContinuousFiltration_perturbedFiltration idx₀ hf.isContinuousFiltration a _ σ.2)
          (isContinuousFiltration_perturbedFiltration idx₀ hf.isContinuousFiltration a _ τ.2)
      have hp_eq : perturbedFiltration idx₀ f a σ.1 p = perturbedFiltration idx₀ f a τ.1 p :=
        closure_minimal hsub_eq hclosed_eq hp_cl
      exact ⟨by simp [hp_eq], by simp [hp_eq]⟩
  · rintro p hp_mem
    rcases Set.mem_iUnion₂.1 hp_mem with ⟨prec, hprec, hp_prec⟩
    refine ⟨?_, fun hp₀ ↦ hprec.2.2.2 ((mem_orderLocus_iff.1 hp_prec).symm.trans
      (mem_orderLocus_iff.1 hp₀))⟩
    obtain ⟨m, i', j', hred', hval_eq, hker⟩ :=
      exists_descending_reduced_pairs_of_eq (fun k ↦ fa k p)
    have hp_inter : p ∈ ⋂ r : Fin m, perturbedCoincidenceLocus idx₀ f a (i' r) (j' r) :=
      mem_iInter.2 fun r ↦ hval_eq r
    obtain ⟨hmn, hsurj⟩ :=
      surjective_mfderiv_pairDiff_of_isMReducedTuple idx₀ hf hreg hred' hp_inter
    let u : B → (Fin m → ℝ) := fun q r ↦ fa (j' r) q - fa (i' r) q
    have hu_smooth : ContMDiff I 𝓘(ℝ, Fin m → ℝ) ∞ u := contMDiff_pi_module_iff.2 fun r ↦
      (contDiff_fst.sub contDiff_snd).contMDiff.comp
        ((hfa_smooth (j' r)).prodMk_space (hfa_smooth (i' r)))
    have hup : u p = 0 := funext fun r ↦ sub_eq_zero.2 (hval_eq r).symm
    obtain ⟨U₁, hpU₁, c, φ₁, hU₁_open, hc_pos, hφ₁_p, hφ₁_coord, _⟩ :=
      exists_localLinearizingBallChart hmn hu_smooth hup hsurj
    let score : TauCeti.SetLike.Face K → ℝ := strictWeakScore idx₀ prec₀
    have hscore := strictWeakScore_props idx₀ hsw₀
    let U₀ : Set B :=
      ⋂ (i : Fin N) (j : Fin N) (_ : fa i p < fa j p), {q : B | fa i q < fa j q}
    have hU₀_open : IsOpen U₀ := isOpen_iInter_of_finite fun _ ↦
      isOpen_iInter_of_finite fun _ ↦
        isOpen_iInter_of_finite fun _ ↦ isOpen_lt (hfa_cont _) (hfa_cont _)
    have hpU₀ : p ∈ U₀ := by simp only [U₀, mem_iInter, mem_ofPred_eq]; exact fun _ _ h ↦ h
    rw [mem_closure_iff]
    intro W hW_open hpW
    let n := Module.finrank ℝ E
    let E_n := EuclideanSpace ℝ (Fin n)
    let v : E_n := WithLp.toLp 2 fun k : Fin n ↦
      if hk : k.1 < m then score (idx₀.symm (j' ⟨k.1, hk⟩)) - score (idx₀.symm (i' ⟨k.1, hk⟩))
      else 0
    have h0_ball : (0 : E_n) ∈ Metric.ball 0 1 := Metric.mem_ball_self zero_lt_one
    have hsymm0 : φ₁.symm ⟨0, h0_ball⟩ = ⟨p, hpU₁⟩ :=
      φ₁.injective (Subtype.ext (by simp [hφ₁_p]))
    let U₂ : Set B := W ∩ U₀
    have hU₂_open : IsOpen U₂ := hW_open.inter hU₀_open
    obtain ⟨O, hO_open, hO_eq⟩ := isOpen_induced_iff.1
      ((hU₂_open.preimage continuous_subtype_val).preimage φ₁.symm.continuous)
    have h0_O : (0 : E_n) ∈ O ∩ Metric.ball 0 1 :=
      ⟨(Set.ext_iff.1 hO_eq ⟨0, h0_ball⟩).2
        (by change (φ₁.symm ⟨0, h0_ball⟩).1 ∈ U₂; rw [hsymm0]; exact ⟨hpW, hpU₀⟩), h0_ball⟩
    obtain ⟨δ, hδ_pos, hball_sub⟩ :=
      Metric.isOpen_iff.1 (hO_open.inter Metric.isOpen_ball) 0 h0_O
    let ε : ℝ := δ / (2 * (‖v‖ + 1))
    have hε_pos : 0 < ε := by positivity
    have hz_mem_δ : ε • v ∈ Metric.ball (0 : E_n) δ := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hε_pos.le]
      have h1 : ‖v‖ < ‖v‖ + 1 := lt_add_one _
      have h2 : ε * ‖v‖ ≤ ε * (‖v‖ + 1) := mul_le_mul_of_nonneg_left h1.le hε_pos.le
      have h3 : ε * (‖v‖ + 1) = δ / 2 := by
        dsimp only [ε]; field_simp [show (‖v‖ + 1 : ℝ) ≠ 0 by positivity]
      linarith
    have hz_O_ball := hball_sub hz_mem_δ
    have hz_ball : ε • v ∈ Metric.ball (0 : E_n) 1 := hz_O_ball.2
    let q_sub : U₁ := φ₁.symm ⟨ε • v, hz_ball⟩
    have hq_mem_U₂ : q_sub.1 ∈ U₂ :=
      (Set.ext_iff.1 hO_eq ⟨ε • v, hz_ball⟩).1 hz_O_ball.1
    refine ⟨q_sub.1, hq_mem_U₂.1, mem_orderLocus_iff_lt_and_eq.2 ⟨?_, ?_⟩⟩
    · have hq_coord : ∀ r : Fin m,
          fa (j' r) q_sub.1 - fa (i' r) q_sub.1 =
            (ε / c) * (score (idx₀.symm (j' r)) - score (idx₀.symm (i' r))) := fun r ↦ by
        have hφ := hφ₁_coord q_sub r
        have hval_r : (φ₁ q_sub : E_n) ⟨r.1, Nat.lt_of_lt_of_le r.2 hmn⟩ =
            ε * (score (idx₀.symm (j' r)) - score (idx₀.symm (i' r))) := by
          have hφ_eq : φ₁ q_sub = ⟨ε • v, hz_ball⟩ := φ₁.apply_symm_apply _
          rw [hφ_eq]
          change ε * v ⟨r.1, Nat.lt_of_lt_of_le r.2 hmn⟩ = _
          simp [v, r.2]
        have huq : c * u q_sub.1 r =
            ε * (score (idx₀.symm (j' r)) - score (idx₀.symm (i' r))) := by
          rw [← hφ, hval_r]
        change u q_sub.1 r = _
        have hc_ne : c ≠ 0 := hc_pos.ne'
        field_simp [hc_ne] at huq ⊢
        linarith
      let x : Fin N → ℝ := fun k ↦ fa k q_sub.1 - (ε / c) * score (idx₀.symm k)
      have hx_eq : ∀ r : Fin m, x (i' r) = x (j' r) := fun r ↦ by
        dsimp only [x]; linarith [hq_coord r]
      have hdiff_eq : ∀ i j : Fin N, fa i p = fa j p →
          fa j q_sub.1 - fa i q_sub.1 =
            (ε / c) * (score (idx₀.symm j) - score (idx₀.symm i)) := fun i j hij ↦ by
        have h := hker x hx_eq i j hij
        dsimp only [x] at h; linarith
      intro σ τ hστ
      let i := idx₀ σ; let j := idx₀ τ
      have hi : idx₀.symm i = σ := idx₀.symm_apply_apply σ
      have hj : idx₀.symm j = τ := idx₀.symm_apply_apply τ
      have hne : σ ≠ τ := fun h ↦ hsw₀.irrefl σ (h ▸ hστ)
      have hp_le : fa i p ≤ fa j p := by
        by_contra hgt
        have hlt_p : fa j p < fa i p := not_le.1 hgt
        have hprec_eq := congrFun (congrFun (mem_orderLocus_iff.1 hp_prec) τ) σ
        simp only [simplexOrder_iff] at hprec_eq
        have hprec_τσ : prec τ σ := hprec_eq.mp (by simpa [fa, hi, hj] using hlt_p)
        rcases hprec.2.1 σ τ hne hστ with hστ' | ⟨_, hnot⟩
        · exact hprec.1.irrefl σ (hprec.1.trans σ τ σ hστ' hprec_τσ)
        · exact hnot hprec_τσ
      rcases lt_or_eq_of_le hp_le with hlt_p | heq_p
      · have hq₀ : q_sub.1 ∈ U₀ := hq_mem_U₂.2
        simp only [U₀, mem_iInter, mem_ofPred_eq] at hq₀
        simpa [fa, hi, hj] using hq₀ i j hlt_p
      · have hd := hdiff_eq i j heq_p
        have hsc : score σ < score τ := (hscore σ τ).1 hστ
        have hec : 0 < ε / c := div_pos hε_pos hc_pos
        rw [hi, hj] at hd
        have hpos : 0 < fa j q_sub.1 - fa i q_sub.1 := hd ▸ mul_pos hec (sub_pos.2 hsc)
        simpa [fa, hi, hj] using sub_pos.1 hpos
    · have hq_coord : ∀ r : Fin m,
          fa (j' r) q_sub.1 - fa (i' r) q_sub.1 =
            (ε / c) * (score (idx₀.symm (j' r)) - score (idx₀.symm (i' r))) := fun r ↦ by
        have hφ := hφ₁_coord q_sub r
        have hval_r : (φ₁ q_sub : E_n) ⟨r.1, Nat.lt_of_lt_of_le r.2 hmn⟩ =
            ε * (score (idx₀.symm (j' r)) - score (idx₀.symm (i' r))) := by
          have hφ_eq : φ₁ q_sub = ⟨ε • v, hz_ball⟩ := φ₁.apply_symm_apply _
          rw [hφ_eq]
          change ε * v ⟨r.1, Nat.lt_of_lt_of_le r.2 hmn⟩ = _
          simp [v, r.2]
        have huq : c * u q_sub.1 r =
            ε * (score (idx₀.symm (j' r)) - score (idx₀.symm (i' r))) := by
          rw [← hφ, hval_r]
        change u q_sub.1 r = _
        have hc_ne : c ≠ 0 := hc_pos.ne'
        field_simp [hc_ne] at huq ⊢
        linarith
      let x : Fin N → ℝ := fun k ↦ fa k q_sub.1 - (ε / c) * score (idx₀.symm k)
      have hx_eq : ∀ r : Fin m, x (i' r) = x (j' r) := fun r ↦ by
        dsimp only [x]; linarith [hq_coord r]
      have hdiff_eq : ∀ i j : Fin N, fa i p = fa j p →
          fa j q_sub.1 - fa i q_sub.1 =
            (ε / c) * (score (idx₀.symm j) - score (idx₀.symm i)) := fun i j hij ↦ by
        have h := hker x hx_eq i j hij
        dsimp only [x] at h; linarith
      intro σ τ h1 h2
      let i := idx₀ σ; let j := idx₀ τ
      have hi : idx₀.symm i = σ := idx₀.symm_apply_apply σ
      have hj : idx₀.symm j = τ := idx₀.symm_apply_apply τ
      obtain ⟨h1', h2'⟩ := hprec.2.2.1 σ τ h1 h2
      have heq_p : fa i p = fa j p := by
        simpa [fa, hi, hj] using (mem_orderLocus_iff_lt_and_eq.1 hp_prec).2 σ τ h1' h2'
      have hd := hdiff_eq i j heq_p
      have hsc : score σ = score τ := (hscore σ τ).2 h1 h2
      rw [hi, hj, hsc, sub_self, mul_zero] at hd
      simpa [fa, hi, hj] using (sub_eq_zero.1 hd).symm

end ClosureOrderLocus

end BoundaryOrders

/-! ### 2. Frontier and Stratification -/

section FrontierAndStratified

variable {E H B V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace B]
  [ChartedSpace H B] [IsManifold I ∞ B] {N : ℕ} {K : PreAbstractSimplicialComplex V}

/-- **Axiom of the Frontier:** under `IsSmoothFiltration` and
`IsOrderStrataRegular`, if `Y₁, Y₂ ∈ genericStrata idx₀ f a (finrank ℝ E)` satisfy
`(Y₂ ∩ closure Y₁).Nonempty`, then `Y₂ ⊆ closure Y₁`. -/
theorem frontier_genericStrata (idx₀ : TauCeti.SetLike.Face K ≃ Fin N)
    {f : Finset V → B → ℝ} (hf : IsSmoothFiltration I K f) {a : Fin N → ℝ}
    (hreg : IsOrderStrataRegular I idx₀ f a) :
    ∀ ⦃Y₁ Y₂ : Set B⦄,
      Y₁ ∈ genericStrata idx₀ f a (Module.finrank ℝ E) →
      Y₂ ∈ genericStrata idx₀ f a (Module.finrank ℝ E) →
      (Y₂ ∩ closure Y₁).Nonempty → Y₂ ⊆ closure Y₁ := by
  classical
  let n := Module.finrank ℝ E
  intro Y₁ Y₂ hY₁ hY₂ ⟨p, hpY₂, hp_cl⟩
  by_cases hEq : Y₁ = Y₂
  · subst hEq; exact subset_closure
  obtain ⟨prec₁, hconst₁⟩ :=
    simplexOrder_eq_on_genericStratum idx₀ hf.isContinuousFiltration hreg.codimensionProper hY₁
  have hY₁_sub : Y₁ ⊆ orderLocus idx₀ f a prec₁ := fun y hy ↦ mem_orderLocus_iff.2 (hconst₁ y hy)
  obtain ⟨y₁, hy₁Y₁⟩ := (isConnected_of_mem_genericStrata idx₀ f a hY₁).nonempty
  have hsw₁ : IsStrictWeakOrder (TauCeti.SetLike.Face K) prec₁ :=
    (hconst₁ y₁ hy₁Y₁) ▸ isStrictWeakOrder_simplexOrder K _
  have hp_not_mem : p ∉ orderLocus idx₀ f a prec₁ := by
    intro hp₁
    obtain ⟨U, hU_open, hpU, hsub⟩ :=
      exists_open_nhds_subsingleton_orderLocus_strata idx₀ hf hreg prec₁ p
    obtain ⟨x, hxU, hxY₁⟩ := mem_closure_iff.1 hp_cl U hU_open hpU
    have hY₁U : (Y₁ ∩ U).Nonempty := ⟨x, hxY₁, hxU⟩
    have hY₂_sub : Y₂ ⊆ orderLocus idx₀ f a prec₁ :=
      subset_orderLocus_of_inter_nonempty idx₀ hf.isContinuousFiltration hreg.codimensionProper hY₂
        ⟨p, hpY₂, hp₁⟩
    exact hEq (hsub ⟨hY₁, hY₁_sub, hY₁U⟩ ⟨hY₂, hY₂_sub, ⟨p, hpY₂, hpU⟩⟩)
  have hp_bdry : p ∈ closure (orderLocus idx₀ f a prec₁) \ orderLocus idx₀ f a prec₁ :=
    ⟨closure_mono hY₁_sub hp_cl, hp_not_mem⟩
  rw [closure_orderLocus_sdiff_eq_biUnion idx₀ hf hreg hsw₁] at hp_bdry
  rcases Set.mem_iUnion₂.1 hp_bdry with ⟨prec₂, hprec₂, hp_prec₂⟩
  have hY₂_sub_prec₂ : Y₂ ⊆ orderLocus idx₀ f a prec₂ :=
    subset_orderLocus_of_inter_nonempty idx₀ hf.isContinuousFiltration hreg.codimensionProper hY₂
      ⟨p, hpY₂, hp_prec₂⟩
  have hY₂_sub_cl : Y₂ ⊆ closure (orderLocus idx₀ f a prec₁) := by
    intro y hy
    have hy_bdry : y ∈ ⋃ prec ∈ boundaryOrders K prec₁, orderLocus idx₀ f a prec :=
      Set.mem_biUnion hprec₂ (hY₂_sub_prec₂ hy)
    rw [← closure_orderLocus_sdiff_eq_biUnion idx₀ hf hreg hsw₁] at hy_bdry
    exact hy_bdry.1
  let Str := {Y : Set B // Y ∈ genericStrata idx₀ f a n}
  let S₁ : Set Str := {Y : Str | Y.1 ⊆ orderLocus idx₀ f a prec₁}
  have hLF : LocallyFinite (fun Y : Str ↦ Y.1) := locallyFinite_genericStrata idx₀ hf hreg
  let f₁ : Str → Set B := fun Y ↦ if Y ∈ S₁ then Y.1 else ∅
  have hLF₁ : LocallyFinite f₁ := hLF.subset fun Y ↦ by
    dsimp [f₁]; split_ifs <;> simp
  have hZ₁_eq : orderLocus idx₀ f a prec₁ = ⋃ Y : Str, f₁ Y := by
    rw [orderLocus_eq_biUnion_strataSubset idx₀ hf.isContinuousFiltration hreg.codimensionProper
      prec₁]
    ext x
    simp only [mem_iUnion, mem_ofPred_eq, exists_prop, f₁, S₁]
    refine ⟨fun ⟨Y, ⟨hY, hsub⟩, hx⟩ ↦ ⟨⟨Y, hY⟩, ?_⟩, fun ⟨Y, hx⟩ ↦ ?_⟩
    · simp [hsub, hx]
    · by_cases hYS : Y.1 ⊆ orderLocus idx₀ f a prec₁
      · simp only [hYS, ↓reduceIte] at hx; exact ⟨Y.1, ⟨Y.2, hYS⟩, hx⟩
      · simp [hYS] at hx
  have hcl_Z₁ : closure (orderLocus idx₀ f a prec₁) = ⋃ Y : Str, closure (f₁ Y) := by
    rw [hZ₁_eq, hLF₁.closure_iUnion]
  let f_other : Str → Set B := fun Y ↦
    if Y ∈ S₁ ∧ Y ≠ ⟨Y₁, hY₁⟩ then closure Y.1 else ∅
  let Z_other : Set B := ⋃ Y : Str, f_other Y
  have hLF_other : LocallyFinite f_other := hLF.closure.subset fun Y ↦ by
    dsimp [f_other]; split_ifs <;> simp
  have hZ_other_closed : IsClosed Z_other :=
    hLF_other.isClosed_iUnion fun Y ↦ by
      dsimp [f_other]; split_ifs <;> simp [isClosed_closure]
  have hY₂_cov : Y₂ ⊆ closure Y₁ ∪ Z_other := fun y hy ↦ by
    have hy_cl := hY₂_sub_cl hy
    rw [hcl_Z₁] at hy_cl
    rcases Set.mem_iUnion.1 hy_cl with ⟨Y, hyY⟩
    by_cases hYS₁ : Y ∈ S₁
    · simp only [f₁, hYS₁, ↓reduceIte] at hyY
      by_cases hYY₁ : Y = ⟨Y₁, hY₁⟩
      · exact Or.inl (by rw [hYY₁] at hyY; exact hyY)
      · exact Or.inr (Set.mem_iUnion.2 ⟨Y, by simp [f_other, hYS₁, hYY₁, hyY]⟩)
    · simp [f₁, hYS₁] at hyY
  have hdisj : closure Y₁ ∩ Z_other = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro y ⟨hy₁, hy_other⟩
    rcases Set.mem_iUnion.1 hy_other with ⟨Y', hyY'⟩
    by_cases hY'S₁ : Y' ∈ S₁ ∧ Y' ≠ ⟨Y₁, hY₁⟩
    · dsimp only [f_other] at hyY'
      split_ifs at hyY'
      obtain ⟨U, hU_open, hyU, hsub⟩ :=
        exists_open_nhds_subsingleton_orderLocus_strata idx₀ hf hreg prec₁ y
      obtain ⟨x₁, hx₁U, hx₁Y₁⟩ := mem_closure_iff.1 hy₁ U hU_open hyU
      obtain ⟨x₂, hx₂U, hx₂Y'⟩ := mem_closure_iff.1 hyY' U hU_open hyU
      have hEq' : Y₁ = Y'.1 :=
        hsub ⟨hY₁, hY₁_sub, ⟨x₁, hx₁Y₁, hx₁U⟩⟩ ⟨Y'.2, hY'S₁.1, ⟨x₂, hx₂Y', hx₂U⟩⟩
      exact hY'S₁.2 (Subtype.ext hEq'.symm)
    · simp [f_other, hY'S₁] at hyY'
  have hY₂_disj : Y₂ ∩ (closure Y₁ ∩ Z_other) = ∅ := by rw [hdisj, inter_empty]
  have hres := isPreconnected_iff_subset_of_disjoint_closed.1
    (isConnected_of_mem_genericStrata idx₀ f a hY₂).isPreconnected
    (closure Y₁) Z_other isClosed_closure hZ_other_closed hY₂_cov hY₂_disj
  refine hres.resolve_right fun hsub ↦ ?_
  have hp_in_other : p ∈ Z_other := hsub hpY₂
  exact (Set.eq_empty_iff_forall_notMem.1 hdisj p) ⟨hp_cl, hp_in_other⟩

/-- Construct the `ManifoldStratification` of `B` from `IsSmoothFiltration` and
`IsOrderStrataRegular`. -/
noncomputable def genericManifoldStratification (idx₀ : TauCeti.SetLike.Face K ≃ Fin N)
    {f : Finset V → B → ℝ} (hf : IsSmoothFiltration I K f) {a : Fin N → ℝ}
    (hreg : IsOrderStrataRegular I idx₀ f a) :
    ManifoldStratification I B (Module.finrank ℝ E) where
  skeleton := genericSkeleton idx₀ f a (Module.finrank ℝ E)
  isClosed_skeleton := isClosed_genericSkeleton idx₀ hf.isContinuousFiltration a _
  skeleton_mono := genericSkeleton_mono idx₀ f a _
  skeleton_last := genericSkeleton_last idx₀ f a _
  isEmbeddedSubmanifold_diff :=
    isEmbeddedSubmanifold_diffSkeleton_genericSkeleton idx₀ hf.isContinuousFiltration
      hreg.codimensionProper
  locallyFinite_strata := by
    intro p
    obtain ⟨t, ht, hfin⟩ := locallyFinite_genericStrata idx₀ hf hreg p
    refine ⟨t, ht, Set.Finite.subset
      ((hfin.image Subtype.val).preimage Subtype.val_injective.injOn) ?_⟩
    intro Y hY
    exact ⟨⟨Y.1, by rw [genericStrata_def]; exact Y.2⟩, hY, rfl⟩
  frontier_axiom := by
    simpa only [← genericStrata_def] using frontier_genericStrata idx₀ hf hreg

@[simp]
theorem genericManifoldStratification_skeleton (idx₀ : TauCeti.SetLike.Face K ≃ Fin N)
    {f : Finset V → B → ℝ} (hf : IsSmoothFiltration I K f) {a : Fin N → ℝ}
    (hreg : IsOrderStrataRegular I idx₀ f a) :
    (genericManifoldStratification idx₀ hf hreg).skeleton =
      genericSkeleton idx₀ f a (Module.finrank ℝ E) := by
  rw [genericManifoldStratification]

@[simp]
theorem genericManifoldStratification_strata (idx₀ : TauCeti.SetLike.Face K ≃ Fin N)
    {f : Finset V → B → ℝ} (hf : IsSmoothFiltration I K f) {a : Fin N → ℝ}
    (hreg : IsOrderStrataRegular I idx₀ f a) :
    (genericManifoldStratification idx₀ hf hreg).strata =
      genericStrata idx₀ f a (Module.finrank ℝ E) :=
  calc (genericManifoldStratification idx₀ hf hreg).strata
      = strataSets (genericManifoldStratification idx₀ hf hreg).skeleton := rfl
    _ = strataSets (genericSkeleton idx₀ f a (Module.finrank ℝ E)) :=
        congrArg strataSets (genericManifoldStratification_skeleton idx₀ hf hreg)
    _ = genericStrata idx₀ f a (Module.finrank ℝ E) :=
        (genericStrata_def idx₀ f a (Module.finrank ℝ E)).symm

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ B] in
/-- Any `ManifoldStratification` of a compact space `B` has finitely many strata. -/
theorem finite_strata_of_compactSpace [CompactSpace B] {n : ℕ}
    (S : ManifoldStratification I B n) : S.strata.Finite := by
  classical
  choose t ht_nhds ht_fin using fun p : B ↦ S.locallyFinite_strata p
  have hcov : Set.univ ⊆ ⋃ p : B, interior (t p) := fun p _ ↦
    mem_iUnion.2 ⟨p, mem_interior_iff_mem_nhds.2 (ht_nhds p)⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun p ↦ interior (t p))
    (fun _ ↦ isOpen_interior) hcov
  have huniv : (Set.univ : Set S.Stratum) ⊆ ⋃ p ∈ s, {Y : S.Stratum | (Y.1 ∩ t p).Nonempty} := by
    intro Y _
    obtain ⟨y, hy⟩ := (S.isConnected_of_mem_strata Y.2).nonempty
    rcases mem_iUnion₂.1 (hs (mem_univ y)) with ⟨p, hp, hyp⟩
    exact mem_iUnion₂.2 ⟨p, hp, y, hy, interior_subset hyp⟩
  have hfin_str : (Set.univ : Set S.Stratum).Finite :=
    (s.finite_toSet.biUnion fun p _ ↦ ht_fin p).subset huniv
  have : Finite S.Stratum := Set.finite_univ_iff.1 hfin_str
  exact Set.finite_coe_iff.1 this

theorem finite_faces_of_equiv {N : ℕ} {K : PreAbstractSimplicialComplex V}
    (idx₀ : TauCeti.SetLike.Face K ≃ Fin N) : K.faces.Finite := by
  have : Finite (TauCeti.SetLike.Face K) := Finite.of_equiv _ idx₀.symm
  have hK : K.faces = Subtype.val '' (Set.univ : Set (TauCeti.SetLike.Face K)) := by
    ext σ; exact ⟨fun hσ ↦ ⟨⟨σ, hσ⟩, mem_univ _, rfl⟩, fun ⟨τ, _, hτ⟩ ↦ hτ ▸ τ.2⟩
  rw [hK]; exact Set.finite_univ.image Subtype.val

/-- Deterministic stratification and constant persistence diagram template for any regular
perturbation `a ∈ perturbationCone N`. -/
theorem stratification_of_isOrderStrataRegular [CompactSpace B]
    (idx₀ : TauCeti.SetLike.Face K ≃ Fin N) (hidx₀ : IsFaceCompatibleOrder K idx₀)
    {f : Finset V → B → ℝ} (hf : IsSmoothFiltration I K f)
    (hf_mono : ∀ p : B, K.IsFaceMonotone (fun σ ↦ f σ p))
    {a : Fin N → ℝ} (ha : a ∈ perturbationCone N) (hreg : IsOrderStrataRegular I idx₀ f a)
    [DecidablePred (· ∉ diagramDiagonal)] :
    ∃ S : ManifoldStratification I B (Module.finrank ℝ E),
      S.skeleton = genericSkeleton idx₀ f a (Module.finrank ℝ E) ∧
      S.strata.Finite ∧
      ∀ Y ∈ S.strata, ∃ (prec_Y : TauCeti.SetLike.Face K → TauCeti.SetLike.Face K → Prop)
        (T_Y : ℕ → Finset (BirthDeathEntry K)),
        (∀ p ∈ Y, simplexOrder K (fun σ ↦ perturbedFiltration idx₀ f a σ p) = prec_Y) ∧
        (∀ (p : B) (_hp : p ∈ Y) (q : ℕ),
          let fp := fun σ ↦ perturbedFiltration idx₀ f a σ p
          let hfp : K.IsFaceMonotone fp := isFaceMonotone_perturbedFiltration hidx₀ (hf_mono p) ha
          let hK := finite_faces_of_equiv idx₀
          birthDeathTemplate (isFaceCompatibleOrder_induced hidx₀ hfp) q = T_Y q ∧
          (((T_Y q).val.map (evalBirthDeathEntry fp)).filter (· ∉ diagramDiagonal)) =
            offDiagPersistenceMultiset hK hfp q ∧
          persistenceDiagramSet hK hfp q =
            diagramDiagonal ∪ evalBirthDeathEntry fp '' (T_Y q : Set (BirthDeathEntry K))) := by
  classical
  let S := genericManifoldStratification idx₀ hf hreg
  refine ⟨S, genericManifoldStratification_skeleton idx₀ hf hreg,
    finite_strata_of_compactSpace S, fun Y hY ↦ ?_⟩
  have hY' : Y ∈ genericStrata idx₀ f a (Module.finrank ℝ E) :=
    (genericManifoldStratification_strata idx₀ hf hreg) ▸ hY
  obtain ⟨prec_Y, hconst⟩ :=
    simplexOrder_eq_on_genericStratum idx₀ hf.isContinuousFiltration hreg.codimensionProper hY'
  obtain ⟨p₀, hp₀Y⟩ := (S.isConnected_of_mem_strata hY).nonempty
  let fp₀ := fun σ ↦ perturbedFiltration idx₀ f a σ p₀
  let hfp₀ : K.IsFaceMonotone fp₀ := isFaceMonotone_perturbedFiltration hidx₀ (hf_mono p₀) ha
  let T_Y : ℕ → Finset (BirthDeathEntry K) := fun q ↦
    birthDeathTemplate (isFaceCompatibleOrder_induced hidx₀ hfp₀) q
  refine ⟨prec_Y, T_Y, hconst, fun p hp q ↦ ?_⟩
  let fp := fun σ ↦ perturbedFiltration idx₀ f a σ p
  let hfp : K.IsFaceMonotone fp := isFaceMonotone_perturbedFiltration hidx₀ (hf_mono p) ha
  have hord : simplexOrder K fp = simplexOrder K fp₀ := (hconst p hp).trans (hconst p₀ hp₀Y).symm
  have hT_eq : birthDeathTemplate (isFaceCompatibleOrder_induced hidx₀ hfp) q = T_Y q :=
    (birthDeathTemplate_induced_eq_of_simplexOrder_eq hidx₀ hfp hfp₀ hord q).2
  refine ⟨hT_eq, ?_, ?_⟩
  · rw [← hT_eq]
    exact filter_map_evalBirthDeathEntry_eq_offDiagPersistenceMultiset (finite_faces_of_equiv idx₀)
      hfp (isCompatibleSimplexIndexing_induced hidx₀ hfp) q
  · rw [← hT_eq]
    exact persistenceDiagramSet_eq_union_image_birthDeathTemplate (finite_faces_of_equiv idx₀)
      hfp (isCompatibleSimplexIndexing_induced hidx₀ hfp) q

/-- **Theorem 4.15:** for a smooth compact manifold `B` and smooth
fibered filtration `f` on `(K, idx₀)`, for almost every `a ∈ perturbationCone N`, `{B^m_a}` is a
finite stratification of `B` on each stratum `Y` of which the perturbed simplex order and all
degree-`q` birth/death templates `T_Y q` are constant, recovering `offDiagPersistenceMultiset` and
`persistenceDiagramSet`. -/
theorem thm_stratified [CompactSpace B]
    (idx₀ : TauCeti.SetLike.Face K ≃ Fin N) (hidx₀ : IsFaceCompatibleOrder K idx₀)
    {f : Finset V → B → ℝ} (hf : IsSmoothFiltration I K f)
    (hf_mono : ∀ p : B, K.IsFaceMonotone (fun σ ↦ f σ p))
    [DecidablePred (· ∉ diagramDiagonal)] :
    ∀ᵐ a ∂(MeasureTheory.volume.restrict (perturbationCone N)),
      ∃ (ha : a ∈ perturbationCone N) (S : ManifoldStratification I B (Module.finrank ℝ E)),
        S.skeleton = genericSkeleton idx₀ f a (Module.finrank ℝ E) ∧
        S.strata.Finite ∧
        ∀ Y ∈ S.strata, ∃ (prec_Y : TauCeti.SetLike.Face K → TauCeti.SetLike.Face K → Prop)
          (T_Y : ℕ → Finset (BirthDeathEntry K)),
          (∀ p ∈ Y, simplexOrder K (fun σ ↦ perturbedFiltration idx₀ f a σ p) = prec_Y) ∧
          (∀ (p : B) (_hp : p ∈ Y) (q : ℕ),
            let fp := fun σ ↦ perturbedFiltration idx₀ f a σ p
            let hfp : K.IsFaceMonotone fp := isFaceMonotone_perturbedFiltration hidx₀ (hf_mono p) ha
            let hK := finite_faces_of_equiv idx₀
            birthDeathTemplate (isFaceCompatibleOrder_induced hidx₀ hfp) q = T_Y q ∧
            (((T_Y q).val.map (evalBirthDeathEntry fp)).filter (· ∉ diagramDiagonal)) =
              offDiagPersistenceMultiset hK hfp q ∧
            persistenceDiagramSet hK hfp q =
              diagramDiagonal ∪ evalBirthDeathEntry fp '' (T_Y q : Set (BirthDeathEntry K))) := by
  have hae_cone : ∀ᵐ a ∂(MeasureTheory.volume.restrict (perturbationCone N)),
      a ∈ perturbationCone N := ae_restrict_mem (measurableSet_perturbationCone N)
  refine (hae_cone.and (ae_isOrderStrataRegular idx₀ hf)).mono fun a ⟨ha, hreg⟩ ↦ ?_
  obtain ⟨S, hskel, hfin, hY⟩ :=
    stratification_of_isOrderStrataRegular idx₀ hidx₀ hf hf_mono ha hreg
  refine ⟨ha, S, hskel, hfin, fun Y hYm ↦ ?_⟩
  obtain ⟨prec_Y, T_Y, hconst, hpd⟩ := hY Y hYm
  exact ⟨prec_Y, T_Y, hconst, fun p hp q ↦ hpd p hp q⟩

end FrontierAndStratified

end Papers.arxiv_2210_05124

end
