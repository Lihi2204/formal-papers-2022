module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John K. Aceti, Jeremy Brazas, "Elements of
   higher homotopy groups undetectable by polyhedral approximation", arXiv:2208.06645 (v1),
   https://arxiv.org/abs/2208.06645, DOI: https://doi.org/10.2140/pjm.2023.322.221. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_06645.StarRefinement
public import TauCeti.AlgebraicTopology.SimplicialComplex.Pure
public import TauCeti.AlgebraicTopology.SimplicialComplex.Skeleton

import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Cone
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Relabel.Basic
import TauCeti.AlgebraicTopology.Sphere.Contractible
import TauCeti.Geometry.Manifold.LocallyContractible

/-!
# $n$-Refinements, Relative Skeleta, and Recursive Simplicial Extensions

Second part of Section 4 ("Recursive Extension Lemmas") of Aceti–Brazas (`arXiv:2208.06645v1`):
$n$-refinements ($\mathcal{V} \succeq^n \mathcal{U}$), $n$-barycentric-star refinements
($\mathcal{V} \succeq_*^n \mathcal{U}$), existence of $n$-barycentric-star refinements and iterated
cover chains on paracompact Hausdorff $LC^n$ spaces, relative skeleta $M[k] = L \cup K_k$,
recursive simplicial extension theorems on pure simplicial complexes, and a path-connected
counterexample on $X = S^1$ showing that purity of $K$ cannot be omitted.

## Main declarations

All declarations below reside in `namespace Papers.arxiv_2208_06645`:

- `OpenCover.IsNRefinement`, `OpenCover.IsNBarycentricStarRefinement`,
  `OpenCover.exists_isNRefinement`, `OpenCover.exists_isNBarycentricStarRefinement`,
  `OpenCover.exists_extension_cover_chain`: $n$-refinements, $n$-barycentric-star refinements
  ($\mathcal{V} \succeq_*^n \mathcal{U}$), and iterated cover chains on paracompact Hausdorff
  $LC^{r-1}$ spaces.
- `supSkeleton`: relative skeleta $M[k] = L \cup K_k$ of an abstract simplicial complex `K` with
  respect to a subcomplex `L ≤ K`.
- `exists_extension_supSkeleton`, `exists_extension_supSkeleton_chain`,
  `exists_extension_supSkeleton_of_isPure_succ`, `exists_extension_skeleton_of_isPure_succ`,
  `exists_extension_realization_of_isPure`: single-step and iterated recursive simplicial
  extensions on pure simplicial complexes.
- `not_exists_extension_without_isPure`: path-connected counterexample on
  $X = S^1 \subseteq \mathbb{R}^2$ and a connected finite 3-complex $K$ on `Fin 6` showing that
  purity of $K$ cannot be dropped in the recursive extension lemmas.

## Source correspondence

- `Revised_arxiv_Spanier_Group_Manuscript.tex` (`arXiv:2208.06645v1`,
  Section 4): Definition 4.4 (lines 398–406), Lemma 4.5 (, lines
  408–416), relative skeleta $M[k] = L \cup K_k$ (line 418), Lemma 4.6 (,
  lines 420–432), and Lemma 4.7 (, lines 436–440).

## Formalization Notes

- **Lemmas 4.6 & 4.7 (, , lines 418–440 of
  `arXiv:2208.06645v1`)**: Line 418 assumes $\dim K = n + 1$ and $\dim L \le n$, whereas line 425
  of the proof uses that for every $k$-simplex $\tau$ of $M[k]$ not in $L$, the set $S_\tau$ of
  $(n + 1)$-simplices of $K$ containing $\tau$ is nonempty, i.e., that $K$ is pure of dimension
  $n + 1$ (`IsPure (n + 1)`). Without purity, both Lemmas 4.6 and 4.7 fail on the path-connected,
  compact, paracompact Hausdorff, locally contractible ($LC^\infty$) target $X = S^1$ and a
  connected finite 3-dimensional complex $K$ (`not_exists_extension_without_isPure`). All
  applications of Lemmas 4.6 and 4.7 in `arXiv:2208.06645v1` ($\mathrm{sd}^m \Delta_{n+1}$ and
  $\mathrm{sd}^m \partial \Delta_{n+2}$) are pure. Lemma 4.6 also lists an unused parameter
  $m \in \mathbb{N}$ in line 421, and its upper bound $k \le n$ is not needed once $K$ is pure;
  both are omitted in `exists_extension_supSkeleton_of_isPure_succ`.
-/

public section

noncomputable section

open Set Filter TopologicalSpace
open scoped Topology

universe u v w

namespace Papers.arxiv_2208_06645

/-! ### $n$-refinements and $n$-barycentric-star refinements -/

namespace OpenCover

section NRefinement

open AbstractSimplicialComplex

variable {X : Type u} [TopologicalSpace X]

/-- `𝒱` is an *$n$-refinement* of `𝒰` ($\mathcal{V} \succeq^n \mathcal{U}$, `n : ℕ∞`) if `𝒱`
refines `𝒰` and every `|∂Δ_{k+1}| → V` (`(k : ℕ∞) ≤ n`, `V ∈ 𝒱`) extends to `|Δ_{k+1}| → U` for
some `U ∈ 𝒰` with `V ⊆ U`. -/
def IsNRefinement (n : ℕ∞) (𝒱 𝒰 : OpenCover X) : Prop :=
  𝒱.Refines 𝒰 ∧ ∀ k : ℕ, (k : ℕ∞) ≤ n → ∀ ⦃V : Opens X⦄, V ∈ 𝒱 →
    ∀ f : C(Realization (standardSuccSimplexBoundary k), X), Set.range f ⊆ V →
      ∃ U ∈ 𝒰, (V : Set X) ⊆ U ∧
        ∃ g : C(Realization (⊤ : AbstractSimplicialComplex (Fin (k + 2))), X),
          Set.range g ⊆ U ∧ g.comp (realizationContinuousMap le_top) = f

theorem isNRefinement_def (n : ℕ∞) (𝒱 𝒰 : OpenCover X) :
    𝒱.IsNRefinement n 𝒰 = (𝒱.Refines 𝒰 ∧ ∀ k : ℕ, (k : ℕ∞) ≤ n → ∀ ⦃V : Opens X⦄, V ∈ 𝒱 →
      ∀ f : C(Realization (standardSuccSimplexBoundary k), X), Set.range f ⊆ V →
        ∃ U ∈ 𝒰, (V : Set X) ⊆ U ∧
          ∃ g : C(Realization (⊤ : AbstractSimplicialComplex (Fin (k + 2))), X),
            Set.range g ⊆ U ∧ g.comp (realizationContinuousMap le_top) = f) := by rfl

theorem isNRefinement_iff {n : ℕ∞} {𝒱 𝒰 : OpenCover X} :
    𝒱.IsNRefinement n 𝒰 ↔ 𝒱.Refines 𝒰 ∧ ∀ k : ℕ, (k : ℕ∞) ≤ n → ∀ ⦃V : Opens X⦄, V ∈ 𝒱 →
      ∀ f : C(Realization (standardSuccSimplexBoundary k), X), Set.range f ⊆ V →
        ∃ U ∈ 𝒰, (V : Set X) ⊆ U ∧
          ∃ g : C(Realization (⊤ : AbstractSimplicialComplex (Fin (k + 2))), X),
            Set.range g ⊆ U ∧ g.comp (realizationContinuousMap le_top) = f := by rfl

/-- `𝒱` is an *$n$-barycentric-star refinement* of `𝒰` ($\mathcal{V} \succeq_*^n \mathcal{U}$,
`n : ℕ∞`) if `𝒱` refines `𝒰` and every `|∂Δ_{k+1}| → 𝒱.star {x}` (`(k : ℕ∞) ≤ n`, `x : X`) extends
to `|Δ_{k+1}| → U` for some `U ∈ 𝒰` with `𝒱.star {x} ⊆ U`. -/
def IsNBarycentricStarRefinement (n : ℕ∞) (𝒱 𝒰 : OpenCover X) : Prop :=
  𝒱.Refines 𝒰 ∧ ∀ k : ℕ, (k : ℕ∞) ≤ n → ∀ x : X,
    ∀ f : C(Realization (standardSuccSimplexBoundary k), X), Set.range f ⊆ 𝒱.star {x} →
      ∃ U ∈ 𝒰, 𝒱.star {x} ⊆ U ∧
        ∃ g : C(Realization (⊤ : AbstractSimplicialComplex (Fin (k + 2))), X),
          Set.range g ⊆ U ∧ g.comp (realizationContinuousMap le_top) = f

theorem isNBarycentricStarRefinement_def (n : ℕ∞) (𝒱 𝒰 : OpenCover X) :
    𝒱.IsNBarycentricStarRefinement n 𝒰 = (𝒱.Refines 𝒰 ∧ ∀ k : ℕ, (k : ℕ∞) ≤ n → ∀ x : X,
      ∀ f : C(Realization (standardSuccSimplexBoundary k), X), Set.range f ⊆ 𝒱.star {x} →
        ∃ U ∈ 𝒰, 𝒱.star {x} ⊆ U ∧
          ∃ g : C(Realization (⊤ : AbstractSimplicialComplex (Fin (k + 2))), X),
            Set.range g ⊆ U ∧ g.comp (realizationContinuousMap le_top) = f) := by rfl

theorem isNBarycentricStarRefinement_iff {n : ℕ∞} {𝒱 𝒰 : OpenCover X} :
    𝒱.IsNBarycentricStarRefinement n 𝒰 ↔ 𝒱.Refines 𝒰 ∧ ∀ k : ℕ, (k : ℕ∞) ≤ n → ∀ x : X,
      ∀ f : C(Realization (standardSuccSimplexBoundary k), X), Set.range f ⊆ 𝒱.star {x} →
        ∃ U ∈ 𝒰, 𝒱.star {x} ⊆ U ∧
          ∃ g : C(Realization (⊤ : AbstractSimplicialComplex (Fin (k + 2))), X),
            Set.range g ⊆ U ∧ g.comp (realizationContinuousMap le_top) = f := by rfl

/-- Every $n$-refinement is an open-cover refinement. -/
theorem IsNRefinement.refines {n : ℕ∞} {𝒱 𝒰 : OpenCover X} (h : 𝒱.IsNRefinement n 𝒰) :
    𝒱.Refines 𝒰 := h.1

/-- Every $n$-barycentric-star refinement is an open-cover refinement. -/
theorem IsNBarycentricStarRefinement.refines {n : ℕ∞} {𝒱 𝒰 : OpenCover X}
    (h : 𝒱.IsNBarycentricStarRefinement n 𝒰) : 𝒱.Refines 𝒰 := h.1

/-- Every $n$-barycentric-star refinement is unconditionally a barycentric-star refinement. -/
theorem IsNBarycentricStarRefinement.isBarycentricStarRefinement {n : ℕ∞} {𝒱 𝒰 : OpenCover X}
    (h : 𝒱.IsNBarycentricStarRefinement n 𝒰) : 𝒱.IsBarycentricStarRefinement 𝒰 := by
  refine isBarycentricStarRefinement_iff.mpr ⟨h.1, fun x ↦ ?_⟩
  have hconst : Set.range (ContinuousMap.const
      (Realization (standardSuccSimplexBoundary 0)) x) ⊆ 𝒱.star {x} :=
    range_const_subset.trans (singleton_subset_iff.mpr (𝒱.mem_star_singleton_self x))
  obtain ⟨U, hU, hUx, -⟩ := h.2 0 zero_le x (ContinuousMap.const _ x) hconst
  exact ⟨U, hU, hUx⟩

/-- $n$-refinements are antitone in `n : ℕ∞`. -/
theorem IsNRefinement.mono {m n : ℕ∞} {𝒱 𝒰 : OpenCover X}
    (h : 𝒱.IsNRefinement n 𝒰) (hmn : m ≤ n) : 𝒱.IsNRefinement m 𝒰 :=
  ⟨h.1, fun k hk ↦ h.2 k (hk.trans hmn)⟩

/-- $n$-barycentric-star refinements are antitone in `n : ℕ∞`. -/
theorem IsNBarycentricStarRefinement.mono {m n : ℕ∞} {𝒱 𝒰 : OpenCover X}
    (h : 𝒱.IsNBarycentricStarRefinement n 𝒰) (hmn : m ≤ n) :
    𝒱.IsNBarycentricStarRefinement m 𝒰 :=
  ⟨h.1, fun k hk ↦ h.2 k (hk.trans hmn)⟩

/-- Composing a barycentric-star refinement with an $n$-refinement yields an $n$-barycentric-star
refinement. -/
theorem IsBarycentricStarRefinement.isNBarycentricStarRefinement_trans {n : ℕ∞}
    {𝒰 𝒱 𝒲 : OpenCover X} (hVW : 𝒱.IsBarycentricStarRefinement 𝒲)
    (hWU : 𝒲.IsNRefinement n 𝒰) : 𝒱.IsNBarycentricStarRefinement n 𝒰 := by
  refine ⟨hVW.refines.trans hWU.refines, fun k hk x f hf ↦ ?_⟩
  obtain ⟨W, hW, hVxW⟩ := hVW.exists_star_singleton_subset x
  obtain ⟨U, hU, hWU_sub, g, hgU, hgf⟩ := hWU.2 k hk hW f (hf.trans hVxW)
  exact ⟨U, hU, hVxW.trans hWU_sub, g, hgU, hgf⟩

/-- On an $LC^n$ space `X`, every open cover `𝒰` admits an $n$-refinement `𝒲`. -/
theorem exists_isNRefinement {n : ℕ∞} (hLC : IsLC n X) (𝒰 : OpenCover X) :
    ∃ 𝒲 : OpenCover X, 𝒲.IsNRefinement n 𝒰 := by
  let idx := Σ (U : {U : Opens X // U ∈ 𝒰}), {x : X // x ∈ U.1}
  have hex : ∀ p : idx, ∃ W : Set X, IsOpen W ∧ p.2.1 ∈ W ∧ W ⊆ p.1.1 ∧
      ∀ k : ℕ, (k : ℕ∞) ≤ n →
        ∀ f : C(Realization (standardSuccSimplexBoundary k), X), Set.range f ⊆ W →
          ∃ g : C(Realization (⊤ : AbstractSimplicialComplex (Fin (k + 2))), X),
            Set.range g ⊆ p.1.1 ∧ g.comp (realizationContinuousMap le_top) = f :=
    fun p ↦ isLCAt_iff_isOpen.mp (hLC.isLCAt p.2.1) p.1.1 p.1.1.2 p.2.2
  choose W hWo hxW hWU hext using hex
  let W_opens : idx → Opens X := fun p ↦ ⟨W p, hWo p⟩
  have hcov : ∀ x : X, ∃ p : idx, x ∈ W_opens p := fun x ↦ by
    obtain ⟨U, hU, hxU⟩ := 𝒰.exists_mem x
    exact ⟨⟨⟨U, hU⟩, ⟨x, hxU⟩⟩, hxW _⟩
  let 𝒲 : OpenCover X := ofIndexed W_opens hcov
  refine ⟨𝒲, ?_, fun k hk V hV f hf ↦ ?_⟩
  · rw [refines_def]
    intro V hV
    obtain ⟨p, rfl⟩ := mem_ofIndexed_iff.mp hV
    exact ⟨p.1.1, p.1.2, hWU p⟩
  · obtain ⟨p, rfl⟩ := mem_ofIndexed_iff.mp hV
    exact ⟨p.1.1, p.1.2, hWU p, hext p k hk f hf⟩

/-- Every open cover `𝒰` of a paracompact Hausdorff $LC^n$ space admits an $n$-barycentric-star
refinement `𝒱`. -/
theorem exists_isNBarycentricStarRefinement [ParacompactSpace X] [T2Space X]
    {n : ℕ∞} (hLC : IsLC n X) (𝒰 : OpenCover X) :
    ∃ 𝒱 : OpenCover X, 𝒱.IsNBarycentricStarRefinement n 𝒰 := by
  obtain ⟨𝒲, hW⟩ := 𝒰.exists_isNRefinement hLC
  obtain ⟨𝒱, hV⟩ := 𝒲.exists_isBarycentricStarRefinement
  exact ⟨𝒱, hV.isNBarycentricStarRefinement_trans hW⟩

/-- On a paracompact Hausdorff space satisfying `IsLC ((r - 1 : ℕ) : ℕ∞) X`, every target open
cover `𝒰` admits an `r`-step recursive-extension cover chain. -/
theorem exists_extension_cover_chain [ParacompactSpace X] [T2Space X]
    (r : ℕ) (hLC : IsLC ((r - 1 : ℕ) : ℕ∞) X) (𝒰 : OpenCover X) :
    ∃ (W : Fin (r + 1) → OpenCover X) (V : Fin r → OpenCover X),
      W (Fin.last r) = 𝒰 ∧
        (∀ j : Fin r, (V j).IsBarycentricStarRefinement (W j.succ)) ∧
        ∀ j : Fin r, (W j.castSucc).IsNBarycentricStarRefinement (j.1 : ℕ∞) (V j) := by
  induction r generalizing 𝒰 with
  | zero => exact ⟨fun _ ↦ 𝒰, Fin.elim0, rfl, fun j ↦ j.elim0, fun j ↦ j.elim0⟩
  | succ r ih =>
    obtain ⟨𝒱_top, hV_top⟩ := 𝒰.exists_isBarycentricStarRefinement
    have hLC_r : IsLC (r : ℕ∞) X := by simpa using hLC
    obtain ⟨𝒲_mid, hW_mid⟩ := 𝒱_top.exists_isNBarycentricStarRefinement hLC_r
    have hLC_prev : IsLC ((r - 1 : ℕ) : ℕ∞) X :=
      hLC_r.mono (WithTop.coe_le_coe.mpr (Nat.sub_le r 1))
    obtain ⟨W', V', hW'_last, hV', hW'⟩ := ih hLC_prev 𝒲_mid
    let W : Fin (r + 2) → OpenCover X := Fin.lastCases 𝒰 W'
    let V : Fin (r + 1) → OpenCover X := Fin.lastCases 𝒱_top V'
    refine ⟨W, V, Fin.lastCases_last, fun j ↦ ?_, fun j ↦ ?_⟩
    · refine Fin.lastCases (by simpa [W, V, Fin.succ_last] using hV_top) (fun i ↦ ?_) j
      have hWs : W i.castSucc.succ = W' i.succ := by
        rw [← Fin.castSucc_succ]; exact Fin.lastCases_castSucc i.succ
      simpa [V, hWs] using hV' i
    · refine Fin.lastCases (by simpa [W, V, hW'_last] using hW_mid) (fun i ↦ ?_) j
      have hWc : W i.castSucc.castSucc = W' i.castSucc := Fin.lastCases_castSucc i.castSucc
      simpa [V, hWc] using hW' i

end NRefinement

end OpenCover

/-! ### Relative skeleta $M[k] = L \cup K_k$ and recursive simplicial extensions -/

section SupSkeleton

open AbstractSimplicialComplex

variable {ι : Type u} (K : AbstractSimplicialComplex ι) (L : PreAbstractSimplicialComplex ι)
  (hL : L ≤ K.toPreAbstractSimplicialComplex)

/-- The relative skeleton $M[k] = L \cup K_k$ of `K` with respect to `L ≤ K`. -/
def supSkeleton (k : ℕ) : AbstractSimplicialComplex ι where
  faces := (L ⊔ (K.skeleton k).toPreAbstractSimplicialComplex).faces
  isRelLowerSet_faces := fun {_} hσ ↦
    ⟨K.isRelLowerSet_faces.prop_of_mem (hσ.elim (fun h ↦ hL h) (fun h ↦ K.skeleton_le k h)),
     fun {_} hτσ hτ ↦
      ((L ⊔ (K.skeleton k).toPreAbstractSimplicialComplex).isRelLowerSet_faces hσ).2 hτσ hτ⟩
  singleton_mem v := Or.inr ((K.skeleton k).singleton_mem v)

@[simp]
theorem supSkeleton_toPreAbstractSimplicialComplex (k : ℕ) :
    (supSkeleton K L hL k).toPreAbstractSimplicialComplex =
      L ⊔ (K.skeleton k).toPreAbstractSimplicialComplex := by
  ext σ; rfl

@[simp]
theorem mem_supSkeleton_iff {K : AbstractSimplicialComplex ι} {L : PreAbstractSimplicialComplex ι}
    {hL : L ≤ K.toPreAbstractSimplicialComplex} {k : ℕ} {σ : Finset ι} :
    σ ∈ supSkeleton K L hL k ↔ σ ∈ L ∨ (σ ∈ K ∧ σ.card ≤ k + 1) := by
  change σ ∈ L ∨ σ ∈ K.skeleton k ↔ _
  rw [mem_skeleton]

/-- Every relative skeleton `supSkeleton K L hL k` is a subcomplex of `K`. -/
theorem supSkeleton_le (k : ℕ) : supSkeleton K L hL k ≤ K := fun _ hσ ↦
  (mem_supSkeleton_iff.mp hσ).elim (fun h ↦ hL h) (fun h ↦ h.1)

/-- Relative skeleta `supSkeleton K L hL k` are monotone in `k`. -/
theorem supSkeleton_mono {j k : ℕ} (hjk : j ≤ k) :
    supSkeleton K L hL j ≤ supSkeleton K L hL k := fun _ hσ ↦
  (mem_supSkeleton_iff.mp hσ).elim
    (fun h ↦ mem_supSkeleton_iff.mpr (Or.inl h))
    (fun ⟨hK, hc⟩ ↦ mem_supSkeleton_iff.mpr
      (Or.inr ⟨hK, hc.trans (Nat.add_le_add_right hjk 1)⟩))

/-- `L` is contained in the underlying precomplex of `supSkeleton K L hL k`. -/
theorem le_supSkeleton (k : ℕ) : L ≤ (supSkeleton K L hL k).toPreAbstractSimplicialComplex :=
  fun _ hσ ↦ mem_supSkeleton_iff.mpr (Or.inl hσ)

/-- The `k`-skeleton `K.skeleton k` is a subcomplex of `supSkeleton K L hL k`. -/
theorem skeleton_le_supSkeleton (k : ℕ) : K.skeleton k ≤ supSkeleton K L hL k :=
  fun _ hσ ↦ mem_supSkeleton_iff.mpr (Or.inr (mem_skeleton.mp hσ))

/-- When every face of `L` has card `≤ n + 1` and `k ≤ n`, `M[k] ≤ K.skeleton n`. -/
theorem supSkeleton_le_skeleton_of_card_le {n k : ℕ} (hLdim : ∀ σ ∈ L, σ.card ≤ n + 1)
    (hkn : k ≤ n) : supSkeleton K L hL k ≤ K.skeleton n := fun σ hσ ↦
  (mem_supSkeleton_iff.mp hσ).elim
    (fun hσL ↦ mem_skeleton.mpr ⟨hL hσL, hLdim σ hσL⟩)
    (fun ⟨hσK, hc⟩ ↦ mem_skeleton.mpr ⟨hσK, hc.trans (Nat.add_le_add_right hkn 1)⟩)

/-- When `L ≤ K.skeleton n`, `supSkeleton K L hL n = K.skeleton n`. -/
theorem supSkeleton_eq_skeleton_of_le {n : ℕ}
    (hLn : L ≤ (K.skeleton n).toPreAbstractSimplicialComplex) :
    supSkeleton K L hL n = K.skeleton n :=
  le_antisymm
    (supSkeleton_le_skeleton_of_card_le K L hL
      (fun _ hσ ↦ (mem_skeleton.mp (mem_toPreAbstractSimplicialComplex.mp (hLn hσ))).2) le_rfl)
    (skeleton_le_supSkeleton K L hL n)

/-- When every face of `K` has card `≤ d + 1`, `supSkeleton K L hL d = K`. -/
theorem supSkeleton_eq_self_of_card_le {d : ℕ} (hK : ∀ σ ∈ K, σ.card ≤ d + 1) :
    supSkeleton K L hL d = K :=
  le_antisymm (supSkeleton_le K L hL d)
    ((skeleton_eq_self_iff.mpr hK).symm.le.trans (skeleton_le_supSkeleton K L hL d))

end SupSkeleton

section RecursiveExtension

open AbstractSimplicialComplex TauCeti.SetLike

private theorem notMem_supSkeleton_pred_iff {ι : Type u} {K : AbstractSimplicialComplex ι}
    {L : PreAbstractSimplicialComplex ι} {hL : L ≤ K.toPreAbstractSimplicialComplex}
    {k : ℕ} (hk1 : 1 ≤ k) {ρ : Finset ι} (hρM₁ : ρ ∈ supSkeleton K L hL k) :
    ρ ∉ supSkeleton K L hL (k - 1) ↔ ρ ∈ K ∧ ρ ∉ L ∧ ρ.card = k + 1 := by
  have hM₁_iff := mem_supSkeleton_iff.mp hρM₁
  rw [mem_supSkeleton_iff]
  refine ⟨fun hnot ↦ ?_, fun ⟨_, hnotL, hcard⟩ h ↦ h.elim hnotL fun ⟨_, hc⟩ ↦ by omega⟩
  rcases hM₁_iff with hρL | ⟨hρK, hcard⟩
  · exact (hnot (Or.inl hρL)).elim
  · have hnotK : ¬ ρ.card ≤ (k - 1) + 1 := fun hc ↦ hnot (Or.inr ⟨hρK, hc⟩)
    exact ⟨hρK, fun hρL ↦ hnot (Or.inl hρL), by omega⟩

/-- **General pure-$d$ recursive simplicial extension step**: let `K` be pure of dimension `d`,
`L ≤ K`, `1 ≤ k`, `𝒱` a barycentric-star refinement of `𝒰`, and `𝒲` a `(k - 1)`-barycentric-star
refinement of `𝒱`. Every `f : |M[k - 1]| → X` controlled on `d`-simplices by `𝒲` extends
continuously to `g : |M[k]| → X` controlled on `d`-simplices by `𝒰`. -/
theorem exists_extension_supSkeleton {ι : Type u} {X : Type v} [TopologicalSpace X]
    {K : AbstractSimplicialComplex ι} {L : PreAbstractSimplicialComplex ι}
    {d k : ℕ} (hk1 : 1 ≤ k)
    (hPure : K.toPreAbstractSimplicialComplex.IsPure d) (hL : L ≤ K.toPreAbstractSimplicialComplex)
    {𝒰 𝒱 𝒲 : OpenCover X} (hUV : 𝒱.IsBarycentricStarRefinement 𝒰)
    (hVW : 𝒲.IsNBarycentricStarRefinement ((k - 1 : ℕ) : ℕ∞) 𝒱)
    (f : C(Realization (supSkeleton K L hL (k - 1)), X))
    (hf : ∀ σ ∈ K, σ.card = d + 1 →
      ∃ W ∈ 𝒲, ∀ z : Realization (supSkeleton K L hL (k - 1)), z.1.support ⊆ σ → f z ∈ W) :
    ∃ g : C(Realization (supSkeleton K L hL k), X),
      g.comp (realizationContinuousMap (supSkeleton_mono K L hL (Nat.sub_le k 1))) = f ∧
        ∀ σ ∈ K, σ.card = d + 1 →
          ∃ U ∈ 𝒰, ∀ z : Realization (supSkeleton K L hL k), z.1.support ⊆ σ → g z ∈ U := by
  classical
  let M₀ := supSkeleton K L hL (k - 1)
  let M₁ := supSkeleton K L hL k
  let hM₀₁ : M₀ ≤ M₁ := supSkeleton_mono K L hL (Nat.sub_le k 1)
  let m : ℕ := k - 1
  have hm2 : m + 2 = k + 1 := by omega
  let TopFace := {σ : Finset ι // σ ∈ K ∧ σ.card = d + 1}
  choose W_top hW_mem hW_map using
    (fun s : TopFace ↦ hf s.1 s.2.1 s.2.2 : ∀ s : TopFace, ∃ W ∈ 𝒲,
      ∀ z : Realization M₀, z.1.support ⊆ s.1 → f z ∈ W)
  let NewSimplex := {τ : Finset ι // τ ∈ K ∧ τ ∉ L ∧ τ.card = k + 1}
  have hbd_le : ∀ t : NewSimplex,
      PreAbstractSimplicialComplex.simplexBoundary t.1 ≤ M₀.toPreAbstractSimplicialComplex := by
    intro t ρ hρ
    obtain ⟨hne, hssub⟩ := PreAbstractSimplicialComplex.mem_simplexBoundary.mp hρ
    have hlt := t.2.2.2 ▸ Finset.card_lt_card hssub
    exact mem_supSkeleton_iff.mpr (Or.inr ⟨(K.isRelLowerSet_faces t.2.1).2 hssub.subset hne,
      by omega⟩)
  have htop_le : ∀ t : NewSimplex,
      PreAbstractSimplicialComplex.simplex t.1 ≤ M₁.toPreAbstractSimplicialComplex := fun t ↦
    PreAbstractSimplicialComplex.simplex_le_iff.mpr fun _ ↦
      mem_supSkeleton_iff.mpr (Or.inr ⟨t.2.1, t.2.2.2.le⟩)
  choose e_τ he_τ using (fun t : NewSimplex ↦
    Function.Embedding.exists_of_card_eq_finset (α := Fin (m + 2)) (s := t.1)
      (by simpa [hm2] using t.2.2.2.symm))
  let P_bd := PreAbstractSimplicialComplex.simplexBoundary (Finset.univ : Finset (Fin (m + 2)))
  let r_bd : ∀ t : NewSimplex, Realization (standardSuccSimplexBoundary m) ≃ₜ
      {z : Realization M₀ // z.1.support ∈ PreAbstractSimplicialComplex.simplexBoundary t.1} :=
    fun t ↦ P_bd.realizationRelabelingHomeomorph (e_τ t)
      (by rw [PreAbstractSimplicialComplex.map_simplexBoundary, ← Finset.map_eq_image, he_τ t])
      (standardSuccSimplexBoundary_toPreAbstractSimplicialComplex m).symm (hbd_le t)
  let P_top := PreAbstractSimplicialComplex.simplex (Finset.univ : Finset (Fin (m + 2)))
  let r_top : ∀ t : NewSimplex, Realization (⊤ : AbstractSimplicialComplex (Fin (m + 2))) ≃ₜ
      {z : Realization M₁ // z.1.support ∈ PreAbstractSimplicialComplex.simplex t.1} :=
    fun t ↦ P_top.realizationRelabelingHomeomorph (e_τ t)
      (by rw [PreAbstractSimplicialComplex.map_simplex, ← Finset.map_eq_image, he_τ t])
      (by dsimp [P_top]; rw [PreAbstractSimplicialComplex.simplex_univ,
        top_toPreAbstractSimplicialComplex]) (htop_le t)
  let x_τ : NewSimplex → X := fun t ↦ f (vertex M₀ (e_τ t 0))
  have hx_mem_W : ∀ (t : NewSimplex) (s : TopFace), t.1 ⊆ s.1 → x_τ t ∈ W_top s := fun t s hts ↦
    hW_map s (vertex M₀ (e_τ t 0)) (by
      rw [support_vertex, Finset.singleton_subset_iff]
      exact hts (he_τ t ▸ Finset.mem_map_of_mem (e_τ t) (Finset.mem_univ 0)))
  let f_τ : ∀ t : NewSimplex, C(Realization (standardSuccSimplexBoundary m), X) := fun t ↦
    ⟨fun x ↦ f ((r_bd t x).1), f.continuous.comp (continuous_subtype_val.comp (r_bd t).continuous)⟩
  have hf_τ_range : ∀ t : NewSimplex, Set.range (f_τ t) ⊆ 𝒲.star {x_τ t} := by
    rintro t _ ⟨x, rfl⟩
    obtain ⟨σ₀, hσ₀K, htσ₀, hσ₀card⟩ := hPure.exists_coface t.2.1
    refine OpenCover.subset_star_singleton_of_mem (hW_mem ⟨σ₀, hσ₀K, hσ₀card⟩)
      (hx_mem_W t ⟨σ₀, hσ₀K, hσ₀card⟩ htσ₀) (hW_map ⟨σ₀, hσ₀K, hσ₀card⟩ (r_bd t x).1 ?_)
    exact (PreAbstractSimplicialComplex.mem_simplexBoundary.mp (r_bd t x).2).2.subset.trans htσ₀
  choose V_τ hV_mem hV_star g_τ hg_range hg_ext using
    fun t : NewSimplex ↦ hVW.2 m le_rfl (x_τ t) (f_τ t) (hf_τ_range t)
  let G_τ : ∀ t : NewSimplex,
      C({z : Realization M₁ // z.1.support ∈ PreAbstractSimplicialComplex.simplex t.1}, X) :=
    fun t ↦ ⟨fun y ↦ g_τ t ((r_top t).symm y), (g_τ t).continuous.comp (r_top t).symm.continuous⟩
  let liftM₀ : ∀ (z : Realization M₁), z.1.support ∈ M₀ → Realization M₀ := fun z hz ↦
    ⟨z.1, mem_realization_iff.mpr
      ⟨z.1.support, hz, by simpa only [carrier_val] using mem_convexHull_carrier M₁ z⟩⟩
  let gFun : Realization M₁ → X := fun z ↦
    if hz : z.1.support ∈ M₀ then f (liftM₀ z hz)
    else
      let ht := (notMem_supSkeleton_pred_iff hk1 (support_mem M₁ z)).mp hz
      G_τ ⟨z.1.support, ht⟩ ⟨z, PreAbstractSimplicialComplex.self_mem_simplex.mpr
        (K.isRelLowerSet_faces.prop_of_mem ht.1)⟩
  have hG_bd : ∀ (t : NewSimplex)
      (y : {z : Realization M₁ // z.1.support ∈ PreAbstractSimplicialComplex.simplex t.1}),
      y.1.1.support ≠ t.1 → ∃ hyM₀ : y.1.1.support ∈ M₀, G_τ t y = f (liftM₀ y.1 hyM₀) := by
    intro t y hy_ne
    have hy_bd :=
      PreAbstractSimplicialComplex.mem_simplexBoundary_iff_mem_simplex_ne.mpr ⟨y.2, hy_ne⟩
    refine ⟨hbd_le t hy_bd, ?_⟩
    let z₀ : {z : Realization M₀ //
        z.1.support ∈ PreAbstractSimplicialComplex.simplexBoundary t.1} :=
      ⟨liftM₀ y.1 (hbd_le t hy_bd), hy_bd⟩
    have hsymm_eq : (r_top t).symm y = realizationMap le_top ((r_bd t).symm z₀) := Subtype.ext (by
      rw [realizationMap_val, PreAbstractSimplicialComplex.realizationRelabelingHomeomorph_symm_val,
        PreAbstractSimplicialComplex.realizationRelabelingHomeomorph_symm_val])
    change g_τ t ((r_top t).symm y) = f z₀.1
    have hext_pt := DFunLike.congr_fun (hg_ext t) ((r_bd t).symm z₀)
    simp only [ContinuousMap.comp_apply, coe_realizationContinuousMap, f_τ,
      ContinuousMap.coe_mk] at hext_pt
    rw [hsymm_eq, hext_pt, Homeomorph.apply_symm_apply]
  have hgFun_on_new : ∀ (t : NewSimplex)
      (y : {z : Realization M₁ // z.1.support ∈ PreAbstractSimplicialComplex.simplex t.1}),
      gFun y.1 = G_τ t y := by
    intro t y
    by_cases hz : y.1.1.support ∈ M₀
    · have hy_ne : y.1.1.support ≠ t.1 := fun heq ↦
        ((notMem_supSkeleton_pred_iff hk1 (htop_le t
          (PreAbstractSimplicialComplex.self_mem_simplex.mpr
            (K.isRelLowerSet_faces.prop_of_mem t.2.1)))).mpr ⟨t.2.1, t.2.2.1, t.2.2.2⟩) (heq ▸ hz)
      simpa only [gFun, hz, ↓reduceDIte] using (hG_bd t y hy_ne).2.symm
    · have hy_eq : y.1.1.support = t.1 := by by_contra hne; exact hz (hG_bd t y hne).1
      rcases t with ⟨τ, hτ⟩; rcases y with ⟨z, hz_mem⟩
      dsimp only at hy_eq hz ⊢
      simp only [gFun, hz, ↓reduceDIte]; subst hy_eq; rfl
  have hg_cont : Continuous gFun := by
    refine continuous_iff_faceInclusion.mpr fun ω ↦ ?_
    by_cases hω : ω.1 ∈ M₀
    · have hsupp_mem : ∀ x : StandardSimplex ω.1, (faceInclusion M₁ ω x).1.support ∈ M₀ :=
        support_faceInclusion_mem hM₀₁ hω
      have heq : gFun ∘ faceInclusion M₁ ω = f ∘ faceInclusion M₀ ⟨ω.1, hω⟩ := funext fun x ↦ by
        simp only [Function.comp_apply, gFun, hsupp_mem x, ↓reduceDIte]
        exact congrArg f (Subtype.ext (by simp [liftM₀]))
      exact heq ▸ f.continuous.comp (continuous_faceInclusion M₀ ⟨ω.1, hω⟩)
    · let t_ω : NewSimplex := ⟨ω.1, (notMem_supSkeleton_pred_iff hk1 ω.2).mp hω⟩
      have hsupp_simp : ∀ x : StandardSimplex ω.1,
          (faceInclusion M₁ ω x).1.support ∈ PreAbstractSimplicialComplex.simplex t_ω.1 :=
        fun x ↦ PreAbstractSimplicialComplex.mem_simplex.mpr
          ⟨M₁.isRelLowerSet_faces.prop_of_mem (support_mem M₁ (faceInclusion M₁ ω x)),
            by simpa only [faceInclusion_val] using StandardSimplex.support_subset x⟩
      have heq : gFun ∘ faceInclusion M₁ ω =
          fun x ↦ G_τ t_ω ⟨faceInclusion M₁ ω x, hsupp_simp x⟩ :=
        funext fun x ↦ hgFun_on_new t_ω ⟨faceInclusion M₁ ω x, hsupp_simp x⟩
      exact heq ▸ (G_τ t_ω).continuous.comp ((continuous_faceInclusion M₁ ω).subtype_mk hsupp_simp)
  refine ⟨⟨gFun, hg_cont⟩, ContinuousMap.ext fun z₀ ↦ ?_, fun σ hσK hσcard ↦ ?_⟩
  · have hz₀ : (realizationMap hM₀₁ z₀).1.support ∈ M₀ := by
      rw [realizationMap_val]; exact support_mem M₀ z₀
    simp only [ContinuousMap.comp_apply, coe_realizationContinuousMap, ContinuousMap.coe_mk,
      gFun, hz₀, ↓reduceDIte]
    exact congrArg f (Subtype.ext (realizationMap_val hM₀₁ z₀))
  · let s : TopFace := ⟨σ, hσK, hσcard⟩
    obtain ⟨v₀, hv₀σ⟩ := K.isRelLowerSet_faces.prop_of_mem hσK
    let y_s : X := f (vertex M₀ v₀)
    have hy_sW : y_s ∈ W_top s := hW_map s (vertex M₀ v₀) (by
      rw [support_vertex]; exact Finset.singleton_subset_iff.mpr hv₀σ)
    obtain ⟨U_s, hU_s, hstar_Us⟩ := hUV.exists_star_singleton_subset y_s
    obtain ⟨V₀, hV₀, hWs_V₀⟩ := hVW.refines.exists_subset (hW_mem s)
    have hWs_Us : (W_top s : Set X) ⊆ U_s :=
      hWs_V₀.trans ((OpenCover.subset_star_singleton_of_mem hV₀ (hWs_V₀ hy_sW)).trans hstar_Us)
    refine ⟨U_s, hU_s, fun z hzσ ↦ ?_⟩
    change gFun z ∈ U_s
    by_cases hz : z.1.support ∈ M₀
    · simp only [gFun, hz, ↓reduceDIte]; exact hWs_Us (hW_map s (liftM₀ z hz) hzσ)
    · simp only [gFun, hz, ↓reduceDIte]
      let t_z : NewSimplex :=
        ⟨z.1.support, (notMem_supSkeleton_pred_iff hk1 (support_mem M₁ z)).mp hz⟩
      have hWs_Vt : (W_top s : Set X) ⊆ V_τ t_z :=
        (OpenCover.subset_star_singleton_of_mem (hW_mem s) (hx_mem_W t_z s hzσ)).trans (hV_star t_z)
      exact ((OpenCover.subset_star_singleton_of_mem (hV_mem t_z) (hWs_Vt hy_sW)).trans hstar_Us)
        (hg_range t_z (mem_range_self _))

/-- **Iterated $r$-step pure-$d$ recursive simplicial extension**: given a pure `d`-complex `K`,
`L ≤ K`, and an `r`-step cover chain, every `f₀ : |M[0]| → X` controlled on `d`-simplices by `W 0`
extends continuously to `g : |M[r]| → X` controlled by `W (Fin.last r)`. -/
theorem exists_extension_supSkeleton_chain {ι : Type u} {X : Type v} [TopologicalSpace X]
    {K : AbstractSimplicialComplex ι} {L : PreAbstractSimplicialComplex ι}
    {d r : ℕ} (hPure : K.toPreAbstractSimplicialComplex.IsPure d)
    (hL : L ≤ K.toPreAbstractSimplicialComplex)
    (W : Fin (r + 1) → OpenCover X) (V : Fin r → OpenCover X)
    (hV : ∀ j : Fin r, (V j).IsBarycentricStarRefinement (W j.succ))
    (hW : ∀ j : Fin r, (W j.castSucc).IsNBarycentricStarRefinement (j.1 : ℕ∞) (V j))
    (f₀ : C(Realization (supSkeleton K L hL 0), X))
    (hf₀ : ∀ σ ∈ K, σ.card = d + 1 →
      ∃ U₀ ∈ W 0, ∀ z : Realization (supSkeleton K L hL 0), z.1.support ⊆ σ → f₀ z ∈ U₀) :
    ∃ g : C(Realization (supSkeleton K L hL r), X),
      g.comp (realizationContinuousMap (supSkeleton_mono K L hL (Nat.zero_le r))) = f₀ ∧
        ∀ σ ∈ K, σ.card = d + 1 →
          ∃ U ∈ W (Fin.last r),
            ∀ z : Realization (supSkeleton K L hL r), z.1.support ⊆ σ → g z ∈ U := by
  induction r with
  | zero => exact ⟨f₀, ContinuousMap.ext fun z ↦ by simp, hf₀⟩
  | succ r ih =>
    let W' : Fin (r + 1) → OpenCover X := fun i ↦ W i.castSucc
    let V' : Fin r → OpenCover X := fun j ↦ V j.castSucc
    have hV' : ∀ j : Fin r, (V' j).IsBarycentricStarRefinement (W' j.succ) := fun j ↦ by
      simpa only [W', V', Fin.castSucc_succ] using hV j.castSucc
    have hW' : ∀ j : Fin r, (W' j.castSucc).IsNBarycentricStarRefinement (j.1 : ℕ∞) (V' j) :=
      fun j ↦ hW j.castSucc
    obtain ⟨f_r, hf_r_ext, hf_r_cov⟩ := ih W' V' hV' hW' hf₀
    have hstep_W : (W' (Fin.last r)).IsNBarycentricStarRefinement
        (((r + 1 - 1 : ℕ) : ℕ∞)) (V (Fin.last r)) := by
      simpa only [W', Nat.add_sub_cancel, Fin.val_last] using hW (Fin.last r)
    obtain ⟨g, hg_ext, hg_cov⟩ := exists_extension_supSkeleton (Nat.le_add_left 1 r) hPure hL
      (hV (Fin.last r)) hstep_W f_r hf_r_cov
    refine ⟨g, ContinuousMap.ext fun z ↦ ?_, hg_cov⟩
    have h1 := DFunLike.congr_fun hg_ext
      (realizationMap (supSkeleton_mono K L hL (Nat.zero_le r)) z)
    have h2 := DFunLike.congr_fun hf_r_ext z
    simp only [ContinuousMap.comp_apply, coe_realizationContinuousMap] at h1 h2 ⊢
    have hmap : realizationMap (supSkeleton_mono K L hL (Nat.zero_le (r + 1))) z =
        realizationMap (supSkeleton_mono K L hL (Nat.sub_le (r + 1) 1))
          (realizationMap (supSkeleton_mono K L hL (Nat.zero_le r)) z) := Subtype.ext (by simp)
    rw [hmap, h1, h2]

/-- **Single-step recursive extension on pure `(n + 1)`-complexes**: let `K` be pure of dimension
`n + 1` with subcomplex `L ≤ K` and `1 ≤ k`. Given `𝒱.IsBarycentricStarRefinement 𝒰` and
`𝒲.IsNBarycentricStarRefinement ((k - 1 : ℕ) : ℕ∞) 𝒱`, every `f : |M[k - 1]| → X` sending each
`(n + 1)`-simplex into a member of `𝒲` extends to `g : |M[k]| → X` sending each `(n + 1)`-simplex
into a member of `𝒰`. -/
theorem exists_extension_supSkeleton_of_isPure_succ {ι : Type u} {X : Type v}
    [TopologicalSpace X] {K : AbstractSimplicialComplex ι} {L : PreAbstractSimplicialComplex ι}
    {n k : ℕ} (hk1 : 1 ≤ k) (hPure : K.toPreAbstractSimplicialComplex.IsPure (n + 1))
    (hL : L ≤ K.toPreAbstractSimplicialComplex) {𝒰 𝒱 𝒲 : OpenCover X}
    (hUV : 𝒱.IsBarycentricStarRefinement 𝒰)
    (hVW : 𝒲.IsNBarycentricStarRefinement ((k - 1 : ℕ) : ℕ∞) 𝒱)
    (f : C(Realization (supSkeleton K L hL (k - 1)), X))
    (hf : ∀ σ ∈ K, σ.card = n + 2 →
      ∃ W ∈ 𝒲, ∀ z : Realization (supSkeleton K L hL (k - 1)), z.1.support ⊆ σ → f z ∈ W) :
    ∃ g : C(Realization (supSkeleton K L hL k), X),
      g.comp (realizationContinuousMap (supSkeleton_mono K L hL (Nat.sub_le k 1))) = f ∧
        ∀ σ ∈ K, σ.card = n + 2 →
          ∃ U ∈ 𝒰, ∀ z : Realization (supSkeleton K L hL k), z.1.support ⊆ σ → g z ∈ U :=
  exists_extension_supSkeleton hk1 hPure hL hUV hVW f hf

/-- **Iterated recursive extension to the `n`-skeleton**: on a pure `(n + 1)`-dimensional complex
`K` with `L ≤ K` of dimension at most `n` (`∀ σ ∈ L, σ.card ≤ n + 1`, so `M[n] = K.skeleton n`),
iterating the recursive extension step along an `n`-step cover chain extends `f₀ : |M[0]| → X` to
`f_n : |K.skeleton n| → X` mapping `∂σ` into a member of `W (Fin.last n)` for every
`(n + 1)`-simplex `σ` of `K`. -/
theorem exists_extension_skeleton_of_isPure_succ {ι : Type u} {X : Type v}
    [TopologicalSpace X] {K : AbstractSimplicialComplex ι} {L : PreAbstractSimplicialComplex ι}
    {n : ℕ} (hPure : K.toPreAbstractSimplicialComplex.IsPure (n + 1))
    (hL : L ≤ K.toPreAbstractSimplicialComplex) (hLdim : ∀ σ ∈ L, σ.card ≤ n + 1)
    (W : Fin (n + 1) → OpenCover X) (V : Fin n → OpenCover X)
    (hV : ∀ j : Fin n, (V j).IsBarycentricStarRefinement (W j.succ))
    (hW : ∀ j : Fin n, (W j.castSucc).IsNBarycentricStarRefinement (j.1 : ℕ∞) (V j))
    (f₀ : C(Realization (supSkeleton K L hL 0), X))
    (hf₀ : ∀ σ ∈ K, σ.card = n + 2 →
      ∃ U₀ ∈ W 0, ∀ z : Realization (supSkeleton K L hL 0), z.1.support ⊆ σ → f₀ z ∈ U₀) :
    ∃ f_n : C(Realization (K.skeleton n), X),
      f_n.comp (realizationContinuousMap
        (supSkeleton_le_skeleton_of_card_le K L hL hLdim (Nat.zero_le n))) = f₀ ∧
        ∀ σ ∈ K, σ.card = n + 2 →
          ∃ U ∈ W (Fin.last n),
            ∀ z : Realization (K.skeleton n), z.1.support ⊆ σ → f_n z ∈ U := by
  obtain ⟨g, hg_ext, hg_cov⟩ := exists_extension_supSkeleton_chain hPure hL W V hV hW f₀ hf₀
  have hskel_le : K.skeleton n ≤ supSkeleton K L hL n := skeleton_le_supSkeleton K L hL n
  refine ⟨g.comp (realizationContinuousMap hskel_le), ContinuousMap.ext fun z ↦ ?_,
    fun σ hσK hσcard ↦ ?_⟩
  · have h0 := DFunLike.congr_fun hg_ext z
    simp only [ContinuousMap.comp_apply, coe_realizationContinuousMap] at h0 ⊢
    have hmap : realizationMap hskel_le
        (realizationMap (supSkeleton_le_skeleton_of_card_le K L hL hLdim (Nat.zero_le n)) z) =
        realizationMap (supSkeleton_mono K L hL (Nat.zero_le n)) z := Subtype.ext (by simp)
    rw [hmap, h0]
  · obtain ⟨U, hU, hUmap⟩ := hg_cov σ hσK hσcard
    exact ⟨U, hU, fun z hzσ ↦ by simpa using hUmap (realizationMap hskel_le z) (by simpa using hzσ)⟩

/-- **Full-realization recursive extension (`d = n, r = n`)**: on a pure `n`-dimensional complex `K`
(`M[n] = K`) with `L ≤ K`, iterating `exists_extension_supSkeleton` along an `n`-step cover chain
extends `f₀ : |M[0]| → X` to `g : |K| → X` sending every `n`-simplex of `K` into `W (Fin.last n)`.
-/
theorem exists_extension_realization_of_isPure {ι : Type u} {X : Type v}
    [TopologicalSpace X] {K : AbstractSimplicialComplex ι} {L : PreAbstractSimplicialComplex ι}
    {n : ℕ} (hPure : K.toPreAbstractSimplicialComplex.IsPure n)
    (hL : L ≤ K.toPreAbstractSimplicialComplex)
    (W : Fin (n + 1) → OpenCover X) (V : Fin n → OpenCover X)
    (hV : ∀ j : Fin n, (V j).IsBarycentricStarRefinement (W j.succ))
    (hW : ∀ j : Fin n, (W j.castSucc).IsNBarycentricStarRefinement (j.1 : ℕ∞) (V j))
    (f₀ : C(Realization (supSkeleton K L hL 0), X))
    (hf₀ : ∀ σ ∈ K, σ.card = n + 1 →
      ∃ U₀ ∈ W 0, ∀ z : Realization (supSkeleton K L hL 0), z.1.support ⊆ σ → f₀ z ∈ U₀) :
    ∃ g : C(Realization K, X),
      g.comp (realizationContinuousMap (supSkeleton_le K L hL 0)) = f₀ ∧
        ∀ σ ∈ K, σ.card = n + 1 →
          ∃ U ∈ W (Fin.last n), ∀ z : Realization K, z.1.support ⊆ σ → g z ∈ U := by
  obtain ⟨g_n, hg_ext, hg_cov⟩ := exists_extension_supSkeleton_chain hPure hL W V hV hW f₀ hf₀
  have hK_le : K ≤ supSkeleton K L hL n :=
    (supSkeleton_eq_self_of_card_le K L hL fun _ hσ ↦ hPure.card_le hσ).symm.le
  refine ⟨g_n.comp (realizationContinuousMap hK_le), ContinuousMap.ext fun z ↦ ?_,
    fun σ hσK hσcard ↦ ?_⟩
  · have h0 := DFunLike.congr_fun hg_ext z
    simp only [ContinuousMap.comp_apply, coe_realizationContinuousMap] at h0 ⊢
    have hmap : realizationMap hK_le (realizationMap (supSkeleton_le K L hL 0) z) =
        realizationMap (supSkeleton_mono K L hL (Nat.zero_le n)) z := Subtype.ext (by simp)
    rw [hmap, h0]
  · obtain ⟨U, hU, hUmap⟩ := hg_cov σ hσK hσcard
    exact ⟨U, hU, fun z hzσ ↦ by simpa using hUmap (realizationMap hK_le z) (by simpa using hzσ)⟩

end RecursiveExtension

/-! ### Path-connected counterexample on $S^1$ without purity -/

section NonPureCounterexample

open AbstractSimplicialComplex TauCeti.SetLike

/-- Connected finite 3-dimensional non-pure complex on `Fin 6` formed by gluing the 3-simplex
`{0, 1, 2, 3}` and the 2-simplex `{0, 4, 5}` along the shared vertex `0`. -/
private def connectedNonPureComplex : AbstractSimplicialComplex (Fin 6) where
  faces := {σ | σ.Nonempty ∧ (σ ⊆ {0, 1, 2, 3} ∨ σ ⊆ {0, 4, 5})}
  isRelLowerSet_faces := fun {_} ⟨hσ, hsub⟩ ↦
    ⟨hσ, fun {_} hρσ hρ ↦ ⟨hρ, hsub.elim (fun h ↦ Or.inl (hρσ.trans h))
      (fun h ↦ Or.inr (hρσ.trans h))⟩⟩
  singleton_mem v := ⟨Finset.singleton_nonempty v, by revert v; decide⟩

private theorem isCone_connectedNonPureComplex :
    PreAbstractSimplicialComplex.IsCone
      connectedNonPureComplex.toPreAbstractSimplicialComplex 0 where
  apex_mem := connectedNonPureComplex.singleton_mem 0
  insert_mem _ hσ := ⟨Finset.insert_nonempty 0 _, hσ.2.elim
    (fun h ↦ Or.inl (Finset.insert_subset (by decide) h))
    (fun h ↦ Or.inr (Finset.insert_subset (by decide) h))⟩

private theorem dimension_connectedNonPureComplex :
    PreAbstractSimplicialComplex.dimension
      connectedNonPureComplex.toPreAbstractSimplicialComplex = (3 : WithBot ℕ∞) := by
  refine le_antisymm (PreAbstractSimplicialComplex.dimension_le_iff.mpr fun σ hσ ↦ ?_) ?_
  · have hcard : σ.card ≤ 4 := hσ.2.elim
      (fun h ↦ (Finset.card_le_card h).trans (by decide))
      (fun h ↦ (Finset.card_le_card h).trans (by decide))
    exact_mod_cast (by omega : σ.card - 1 ≤ 3)
  · have hmem : ({0, 1, 2, 3} : Finset (Fin 6)) ∈
        connectedNonPureComplex.toPreAbstractSimplicialComplex :=
      ⟨by decide, Or.inl Subset.rfl⟩
    have hcard : ({0, 1, 2, 3} : Finset (Fin 6)).card = 4 := by decide
    simpa [hcard] using PreAbstractSimplicialComplex.le_dimension hmem

private theorem eq_vertex_of_support_subset_singleton {ι : Type*} {A : AbstractSimplicialComplex ι}
    {v : ι} {z : Realization A} (hsub : z.1.support ⊆ {v}) : z = vertex A v := by
  classical
  apply Subtype.ext
  rw [vertex_val]
  ext w
  by_cases hwv : w = v
  · subst hwv
    have hsum := Realization.sum_eq_one A z
    rw [Finsupp.sum_of_support_subset z.1 hsub _ (fun _ _ ↦ rfl), Finset.sum_singleton] at hsum
    simpa using hsum
  · have hnot : w ∉ z.1.support := fun hw ↦ hwv (Finset.mem_singleton.mp (hsub hw))
    simp [hwv, Finsupp.notMem_support_iff.mp hnot]

private theorem mem_singleton_zero_of_mem_sigma0_tau0 :
    ∀ ⦃v : Fin 6⦄, v ∈ ({0, 1, 2, 3} : Finset (Fin 6)) →
      v ∈ ({0, 4, 5} : Finset (Fin 6)) → v ∈ ({0} : Finset (Fin 6)) := by
  decide

private theorem sphere_two_topological_props :
    let S₁ := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
    PathConnectedSpace S₁ ∧ CompactSpace S₁ ∧ ParacompactSpace S₁ ∧
      LocallyContractibleSpace S₁ ∧ IsLC ⊤ S₁ := by
  let E₂ := EuclideanSpace ℝ (Fin 2)
  let S₁ := Metric.sphere (0 : E₂) 1
  have hpc : PathConnectedSpace S₁ := isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_sphere (E := E₂)
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one)
  have hcomp : CompactSpace S₁ := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E₂) 1)
  have hpara : ParacompactSpace S₁ := by let _ : CompactSpace S₁ := hcomp; exact inferInstance
  have hslc : StronglyLocallyContractibleSpace S₁ := by
    let _ : Fact (Module.finrank ℝ E₂ = 1 + 1) := ⟨finrank_euclideanSpace_fin⟩
    let _ : StronglyLocallyContractibleSpace (EuclideanSpace ℝ (Fin 1)) :=
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 1))).stronglyLocallyContractibleSpace
    exact ChartedSpace.stronglyLocallyContractibleSpace (EuclideanSpace ℝ (Fin 1)) S₁
  refine ⟨hpc, hcomp, hpara, hslc.locallyContractible,
    isLC_top_of_locallyContractible fun x U hU ↦ ?_⟩
  obtain ⟨V, ⟨hVx, hVc⟩, hVU⟩ := (contractible_basis x).mem_iff.mp hU
  exact ⟨V, hVx, hVU, hVc⟩

/-- **Path-connected purity counterexample**: on the path-connected, compact, paracompact Hausdorff,
locally contractible ($LC^\infty$) circle $S^1 \subseteq \mathbb{R}^2$ (`n = 2`, `k = 2`), there
exist a finite complex `K` on `Fin 6` with path-connected realization and exact dimension
`n + 1 = 3`, a 1-dimensional subcomplex `L ≤ K` (`∀ σ ∈ L, σ.card ≤ 3`), a 2-step refinement cover
chain `(W, V)` of $S^1$, and maps `f₀ : |M[0]| → S¹` and `f₁ : |M[1]| → S¹` sending every
3-simplex of `K` into members of `W 0` and `W 1`, respectively, such that neither `f₁` extends
continuously to `|M[2]|` nor `f₀` extends continuously to `|K.skeleton 2|`. -/
theorem not_exists_extension_without_isPure :
    PathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      ParacompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      T2Space (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      LocallyContractibleSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      IsLC ⊤ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      ∃ (K : AbstractSimplicialComplex (Fin 6)) (L : PreAbstractSimplicialComplex (Fin 6))
        (hL : L ≤ K.toPreAbstractSimplicialComplex) (hLdim : ∀ σ ∈ L, σ.card ≤ 2 + 1)
        (W : Fin 3 → OpenCover (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
        (V : Fin 2 → OpenCover (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
        (f₀ : C(Realization (supSkeleton K L hL 0),
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
        (f₁ : C(Realization (supSkeleton K L hL 1),
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)),
        PathConnectedSpace (Realization K) ∧
          PreAbstractSimplicialComplex.dimension K.toPreAbstractSimplicialComplex =
            (3 : WithBot ℕ∞) ∧
          PreAbstractSimplicialComplex.dimension L = (1 : WithBot ℕ∞) ∧
          (∀ j : Fin 2, (V j).IsBarycentricStarRefinement (W j.succ)) ∧
          (∀ j : Fin 2, (W j.castSucc).IsNBarycentricStarRefinement (j.1 : ℕ∞) (V j)) ∧
          (∀ σ ∈ K, σ.card = 4 →
            ∃ U₀ ∈ W 0, ∀ z : Realization (supSkeleton K L hL 0), z.1.support ⊆ σ → f₀ z ∈ U₀) ∧
          (∀ σ ∈ K, σ.card = 4 →
            ∃ W₁ ∈ W 1, ∀ z : Realization (supSkeleton K L hL 1), z.1.support ⊆ σ → f₁ z ∈ W₁) ∧
          (¬ ∃ g : C(Realization (supSkeleton K L hL 2),
              Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1),
              g.comp (realizationContinuousMap (supSkeleton_mono K L hL (by decide : 1 ≤ 2))) =
                f₁) ∧
          ¬ ∃ f₂ : C(Realization (K.skeleton 2),
              Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1),
              f₂.comp (realizationContinuousMap
                (supSkeleton_le_skeleton_of_card_le K L hL hLdim (Nat.zero_le 2))) = f₀ := by
  classical
  let S₁ := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
  obtain ⟨hpc, hcomp, hpara, hlc, hisLC⟩ := sphere_two_topological_props
  refine ⟨hpc, hcomp, hpara, inferInstance, hlc, hisLC, ?_⟩
  let K := connectedNonPureComplex
  let e_τ : Fin 3 ↪ Fin 6 := ⟨![0, 4, 5], by decide⟩
  let τ₀ : Finset (Fin 6) := Finset.univ.image e_τ
  have hτ₀_eq : τ₀ = {0, 4, 5} := by decide
  let L : PreAbstractSimplicialComplex (Fin 6) := PreAbstractSimplicialComplex.simplexBoundary τ₀
  have hL : L ≤ K.toPreAbstractSimplicialComplex := fun σ hσ ↦
    ⟨(PreAbstractSimplicialComplex.mem_simplexBoundary.mp hσ).1,
      Or.inr (hτ₀_eq ▸ (PreAbstractSimplicialComplex.mem_simplexBoundary.mp hσ).2.subset)⟩
  have hL_card2 : ∀ σ ∈ L, σ.card ≤ 2 := fun σ hσ ↦ by
    have hlt := Finset.card_lt_card (PreAbstractSimplicialComplex.mem_simplexBoundary.mp hσ).2
    have hc : τ₀.card = 3 := by decide
    omega
  have hLdim : ∀ σ ∈ L, σ.card ≤ 2 + 1 := fun σ hσ ↦ (hL_card2 σ hσ).trans (by decide)
  have hL_dim_eq : PreAbstractSimplicialComplex.dimension L = (1 : WithBot ℕ∞) := by
    refine le_antisymm (PreAbstractSimplicialComplex.dimension_le_iff.mpr fun σ hσ ↦ ?_) ?_
    · have hc := hL_card2 σ hσ; exact_mod_cast (by omega : σ.card - 1 ≤ 1)
    · have h04 : ({0, 4} : Finset (Fin 6)) ∈ L :=
        PreAbstractSimplicialComplex.mem_simplexBoundary.mpr ⟨by decide, by rw [hτ₀_eq]; decide⟩
      simpa [show ({0, 4} : Finset (Fin 6)).card = 2 by decide] using
        PreAbstractSimplicialComplex.le_dimension h04
  let M₀ := supSkeleton K L hL 0
  let M₁ := supSkeleton K L hL 1
  let B₁ := standardSuccSimplexBoundary 1
  let P_bd := PreAbstractSimplicialComplex.simplexBoundary (Finset.univ : Finset (Fin 3))
  have hP_bd : P_bd = B₁.toPreAbstractSimplicialComplex :=
    (standardSuccSimplexBoundary_toPreAbstractSimplicialComplex 1).symm
  have hmap_bd : P_bd.map e_τ = L := by rw [PreAbstractSimplicialComplex.map_simplexBoundary]
  let r_bd₁ : Realization B₁ ≃ₜ {z : Realization M₁ // z.1.support ∈ L} :=
    P_bd.realizationRelabelingHomeomorph e_τ hmap_bd hP_bd (le_supSkeleton K L hL 1)
  let eS1 : Realization B₁ ≃ₜ S₁ := realizationStandardSuccSimplexBoundaryHomeomorphSphere 1
  let φ_bd : {z : Realization M₁ // z.1.support ∈ L} ≃ₜ S₁ := r_bd₁.symm.trans eS1
  have h0_mem_L : (vertex M₁ 0).1.support ∈ L := by
    rw [support_vertex]
    exact PreAbstractSimplicialComplex.mem_simplexBoundary.mpr ⟨by decide, by rw [hτ₀_eq]; decide⟩
  let c₀ : S₁ := φ_bd ⟨vertex M₁ 0, h0_mem_L⟩
  let f₁Fun : Realization M₁ → S₁ := fun z ↦ if hz : z.1.support ∈ L then φ_bd ⟨z, hz⟩ else c₀
  have hf₁_sigma0 : ∀ z : Realization M₁, z.1.support ⊆ {0, 1, 2, 3} → f₁Fun z = c₀ :=
    fun z hzσ ↦ by
      by_cases hzL : z.1.support ∈ L
      · have hsub0 : z.1.support ⊆ {0} := fun v hv ↦
          mem_singleton_zero_of_mem_sigma0_tau0 (hzσ hv)
            (hτ₀_eq ▸ (PreAbstractSimplicialComplex.mem_simplexBoundary.mp hzL).2.subset hv)
        simp only [f₁Fun, hzL, ↓reduceDIte]
        exact congrArg φ_bd (Subtype.ext (eq_vertex_of_support_subset_singleton hsub0))
      · simp [f₁Fun, hzL]
  have hf₁_cont : Continuous f₁Fun := by
    refine continuous_iff_faceInclusion.mpr fun ω ↦ ?_
    by_cases hωL : ω.1 ∈ L
    · have hsupp : ∀ x : StandardSimplex ω.1, (faceInclusion M₁ ω x).1.support ∈ L :=
        fun x ↦ by simpa using support_faceInclusion_mem (le_supSkeleton K L hL 1) hωL x
      have heq : f₁Fun ∘ faceInclusion M₁ ω = fun x ↦ φ_bd ⟨faceInclusion M₁ ω x, hsupp x⟩ :=
        funext fun x ↦ by simp only [Function.comp_apply, f₁Fun, hsupp x, ↓reduceDIte]
      exact heq ▸ φ_bd.continuous.comp ((continuous_faceInclusion M₁ ω).subtype_mk hsupp)
    · have hω_sub : ω.1 ⊆ {0, 1, 2, 3} := by
        rcases mem_supSkeleton_iff.mp ω.2 with hinL | ⟨⟨hne, hsub⟩, hcard⟩
        · exact (hωL hinL).elim
        · refine hsub.resolve_right fun hsub_τ ↦
            hωL (PreAbstractSimplicialComplex.mem_simplexBoundary.mpr
              ⟨hne, Finset.ssubset_iff_subset_ne.mpr ⟨hτ₀_eq.symm ▸ hsub_τ, fun heq ↦ ?_⟩⟩)
          have hc : ω.1.card = 3 := by rw [heq]; decide
          omega
      have heq : f₁Fun ∘ faceInclusion M₁ ω = fun _ ↦ c₀ := funext fun x ↦ by
        have hx_sub : (faceInclusion M₁ ω x).1.support ⊆ ω.1 := by
          simpa only [faceInclusion_val] using StandardSimplex.support_subset x
        exact hf₁_sigma0 (faceInclusion M₁ ω x) (hx_sub.trans hω_sub)
      exact heq ▸ continuous_const
  let f₁ : C(Realization M₁, S₁) := ⟨f₁Fun, hf₁_cont⟩
  let hM₀₁ : M₀ ≤ M₁ := supSkeleton_mono K L hL (Nat.zero_le 1)
  let f₀ : C(Realization M₀, S₁) := f₁.comp (realizationContinuousMap hM₀₁)
  let _ : ParacompactSpace S₁ := hpara
  obtain ⟨W, V, -, hV, hW⟩ :=
    OpenCover.exists_extension_cover_chain 2 (hisLC.mono le_top) (OpenCover.univ S₁)
  let _ : ContractibleSpace (Realization K) :=
    contractibleSpace_realization_of_isCone isCone_connectedNonPureComplex
  have hσ_sub : ∀ σ ∈ K, σ.card = 4 → σ ⊆ {0, 1, 2, 3} := fun σ hσ hcard ↦
    hσ.2.resolve_right fun hsub_τ ↦ by
      have hle := Finset.card_le_card hsub_τ
      have hc : ({0, 4, 5} : Finset (Fin 6)).card = 3 := by decide
      omega
  have hnot_skel : ¬ ∃ f₂ : C(Realization (K.skeleton 2), S₁),
      f₂.comp (realizationContinuousMap
        (supSkeleton_le_skeleton_of_card_le K L hL hLdim (Nat.zero_le 2))) = f₀ := by
    rintro ⟨f₂, hf₂⟩
    have hτ₀_skel : Finset.univ.image e_τ ∈ K.skeleton 2 :=
      mem_skeleton.mpr ⟨⟨by decide, Or.inr hτ₀_eq.le⟩, by decide⟩
    let T₁ := (⊤ : AbstractSimplicialComplex (Fin 3))
    let hface := realizationTopHomeomorphFace (K.skeleton 2) e_τ hτ₀_skel
    let G : C(Realization T₁, S₁) :=
      ⟨fun w ↦ f₂ (hface w).1, f₂.continuous.comp (continuous_subtype_val.comp hface.continuous)⟩
    let hM₀_skel := supSkeleton_le_skeleton_of_card_le K L hL hLdim (Nat.zero_le 2)
    let r_bd₀ := P_bd.realizationRelabelingHomeomorph e_τ hmap_bd hP_bd (le_supSkeleton K L hL 0)
    have hG_bd : ∀ y : Realization B₁, G (realizationMap le_top y) = eS1 y := fun y ↦ by
      have hpt₁ : (hface (realizationMap le_top y)).1 = realizationMap hM₀_skel (r_bd₀ y).1 := by
        apply Subtype.ext; rw [realizationTopHomeomorphFace_val, realizationMap_val,
          realizationMap_val, PreAbstractSimplicialComplex.realizationRelabelingHomeomorph_val]
      have hpt₂ : realizationMap hM₀₁ (r_bd₀ y).1 = (r_bd₁ y).1 := by
        apply Subtype.ext; rw [realizationMap_val,
          PreAbstractSimplicialComplex.realizationRelabelingHomeomorph_val,
          PreAbstractSimplicialComplex.realizationRelabelingHomeomorph_val]
      change f₂ (hface (realizationMap le_top y)).1 = eS1 y
      have hf₂_eq := DFunLike.congr_fun hf₂ (r_bd₀ y).1
      simp only [ContinuousMap.comp_apply, coe_realizationContinuousMap, f₀] at hf₂_eq
      rw [hpt₁, hf₂_eq, hpt₂]
      change f₁Fun (r_bd₁ y).1 = eS1 y
      simp only [f₁Fun, (r_bd₁ y).2, ↓reduceDIte, φ_bd, Homeomorph.trans_apply, Subtype.coe_eta,
        Homeomorph.symm_apply_apply]
    let ι_S1 : C(S₁, Realization T₁) := ⟨fun s ↦ realizationMap le_top (eS1.symm s),
      (continuous_realizationMap le_top).comp eS1.symm.continuous⟩
    have hcomp_id : G.comp ι_S1 = ContinuousMap.id S₁ :=
      ContinuousMap.ext fun s ↦ (hG_bd (eS1.symm s)).trans (eS1.apply_symm_apply s)
    let _ : ContractibleSpace (Realization T₁) := contractibleSpace_realization_of_isCone
      ⟨T₁.singleton_mem 0, fun _ _ ↦
        TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (Finset.insert_nonempty 0 _)⟩
    have hid_null : (ContinuousMap.id S₁).Nullhomotopic :=
      hcomp_id ▸ ((id_nullhomotopic (Realization T₁)).comp_right G).comp_left ι_S1
    exact TauCeti.not_contractibleSpace_sphere ((contractible_iff_id_nullhomotopic S₁).mpr hid_null)
  refine ⟨K, L, hL, hLdim, W, V, f₀, f₁, inferInstance, dimension_connectedNonPureComplex,
    hL_dim_eq, hV, hW, fun σ hσ hcard ↦ ?_, fun σ hσ hcard ↦ ?_, ?_, hnot_skel⟩
  · obtain ⟨U₀, hU₀, hc₀⟩ := (W 0).exists_mem c₀
    refine ⟨U₀, hU₀, fun z hzσ ↦ ?_⟩
    have hz_sub : (realizationMap hM₀₁ z).1.support ⊆ {0, 1, 2, 3} := by
      rw [realizationMap_val]; exact hzσ.trans (hσ_sub σ hσ hcard)
    simp only [f₀, ContinuousMap.comp_apply, coe_realizationContinuousMap]
    change f₁Fun (realizationMap hM₀₁ z) ∈ U₀
    rwa [hf₁_sigma0 (realizationMap hM₀₁ z) hz_sub]
  · obtain ⟨W₁, hW₁, hc₀⟩ := (W 1).exists_mem c₀
    refine ⟨W₁, hW₁, fun z hzσ ↦ ?_⟩
    change f₁Fun z ∈ W₁; rwa [hf₁_sigma0 z (hzσ.trans (hσ_sub σ hσ hcard))]
  · rintro ⟨g, hg⟩
    let hskel : K.skeleton 2 ≤ supSkeleton K L hL 2 := skeleton_le_supSkeleton K L hL 2
    refine hnot_skel ⟨g.comp (realizationContinuousMap hskel), ContinuousMap.ext fun z ↦ ?_⟩
    have hg_z := DFunLike.congr_fun hg (realizationMap hM₀₁ z)
    simp only [ContinuousMap.comp_apply, coe_realizationContinuousMap, f₀] at hg_z ⊢
    have hmap : realizationMap hskel
        (realizationMap (supSkeleton_le_skeleton_of_card_le K L hL hLdim (Nat.zero_le 2)) z) =
        realizationMap (supSkeleton_mono K L hL (by decide : 1 ≤ 2)) (realizationMap hM₀₁ z) :=
      Subtype.ext (by simp)
    rw [hmap, hg_z]

end NonPureCounterexample

end Papers.arxiv_2208_06645
