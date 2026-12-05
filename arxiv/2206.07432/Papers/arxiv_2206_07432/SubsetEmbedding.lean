module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcin Wnuk, "A Short Note on Compact
   Embeddings of Reproducing Kernel Hilbert Spaces in $L^2$ and Infinite-variate Function
   Approximation", arXiv:2206.07432, https://arxiv.org/abs/2206.07432. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_07432.FinTensorEmbedding

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Finite-Subset Tensor Product RKHS Embeddings into Infinite-Product $L^2$

Construction and spectral/orthogonality properties of the canonical embedding
$S_u : H_u \to L^2(\Omega^{\mathbb{N}}, \mu^{\mathbb{N}})$ for each finite coordinate subset
$u \subset \mathbb{N}$ (`Finset ℕ`):

1. **Coordinate-subset RKHS identification**: projection `subsetProj u` and linear isometric
   equivalence `subsetEquivFinTensorProd u` between `SubsetSpace (posSemidef_scalarKernel) u` and
   the `u.card`-fold tensor product RKHS `FinTensorProdSpace`.
2. **Coordinate-subset embedding $S_u$**: `subsetToInfiniteL2CLM hL2 u`, its almost-everywhere
   pointwise representation (`coeFn_subsetToInfiniteL2CLM`), operator norm bound
   `‖rkhsToL2CLM hL2‖ ^ u.card` (`norm_subsetToInfiniteL2CLM_le`), near-maximizing unit vector
   existence (`exists_norm_sq_subsetToInfiniteL2CLM_gt`), compactness preservation
   (`isCompactOperator_subsetToInfiniteL2CLM`), $L^2$-orthogonality across distinct subsets under
   the ANOVA condition (`inner_subsetToInfiniteL2CLM_eq_zero_of_ne`), and injectivity preservation
   (`injective_subsetToInfiniteL2CLM`).

## Main declarations

* `subsetProj`, `subsetEquivFinTensorProd`, `subsetEquivFinTensorProd_apply_coe`
* `subsetToInfiniteL2CLM`, `coeFn_subsetToInfiniteL2CLM`, `norm_subsetToInfiniteL2CLM_le`,
  `isCompactOperator_subsetToInfiniteL2CLM`, `exists_norm_sq_subsetToInfiniteL2CLM_gt`,
  `inner_subsetToInfiniteL2CLM_eq_zero_of_ne`, `injective_subsetToInfiniteL2CLM`

## Source correspondence

* `CompactEmbedding3.tex` (`arXiv:2206.07432v1`):
  - Section 2, `\label{InfDim}` and `\label{InfDimThm}` proof (lines 558–588, 601–636):
    `subsetEquivFinTensorProd`, `subsetToInfiniteL2CLM`, `norm_subsetToInfiniteL2CLM_le`,
    `isCompactOperator_subsetToInfiniteL2CLM`, `exists_norm_sq_subsetToInfiniteL2CLM_gt`,
    `inner_subsetToInfiniteL2CLM_eq_zero_of_ne`.

## Formalization notes

* In Section 2 (`\label{InfDim}`), the ANOVA zero-mean condition
  $\int_\Omega k(s, t) \, d\mu(t) = 0$ was placed inside `\begin{comment}...\end{comment}` in the
  source TeX; it is stated explicitly as `IsAnovaKernel H μ` in
  `inner_subsetToInfiniteL2CLM_eq_zero_of_ne`.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_07432

open Bornology Filter MeasureTheory RKHS Set TopologicalSpace UniformSpace
open scoped ENNReal InnerProductSpace Topology TensorProduct

/-! ### 3. Coordinate-Subset Embedding $S_u : H_u \to L^2(\Omega^{\mathbb{N}}, \mu^{\mathbb{N}})$ -/

section SubsetEmbedding

variable {Ω H : Type*} [Nonempty Ω] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Ω ℝ]

/-- Canonical projection `(ℕ → Ω) → (Fin u.card → Ω)` onto the coordinates of `u : Finset ℕ`. -/
def subsetProj (u : Finset ℕ) (x : ℕ → Ω) : Fin u.card → Ω :=
  fun i ↦ x ((Finset.equivFin u).symm i)

omit [Nonempty Ω] in
private lemma measurePreserving_subsetProj (u : Finset ℕ) :
    MeasurePreserving (subsetProj u) (infiniteProductMeasure μ)
      (Measure.pi fun _ : Fin u.card ↦ μ) := by
  let e : Fin u.card ≃ u := (Finset.equivFin u).symm
  have h1 : MeasurePreserving u.restrict (infiniteProductMeasure μ) (Measure.pi fun _ : u ↦ μ) := by
    rw [infiniteProductMeasure_def]
    exact ⟨u.measurable_restrict, Measure.infinitePi_map_restrict (fun _ : ℕ ↦ μ)⟩
  have h2 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : u ↦ Ω) e).symm
      (Measure.pi fun _ : u ↦ μ) (Measure.pi fun _ : Fin u.card ↦ μ) :=
    (measurePreserving_piCongrLeft (fun _ : u ↦ μ) e).symm
  exact h2.comp h1

/-- Canonical linear isometric equivalence between `SubsetSpace (posSemidef_scalarKernel) u` and
`FinTensorProdSpace (Fin u.card) H`. -/
def subsetEquivFinTensorProd (u : Finset ℕ) :
    SubsetSpace (posSemidef_scalarKernel (H := H)) u ≃ₗᵢ[ℝ]
      FinTensorProdSpace (𝕜 := ℝ) (fun _ : Fin u.card ↦ Ω) (fun _ : Fin u.card ↦ H) := by
  let hk_u := posSemidef_subsetKernel (posSemidef_scalarKernel (H := H)) u
  let e : Fin u.card ≃ u := (Finset.equivFin u).symm
  let ψ₁ : (ℕ → Ω) → SubsetSpace (posSemidef_scalarKernel (H := H)) u :=
    fun x ↦ RKHS.kerFun (SubsetSpace (posSemidef_scalarKernel (H := H)) u) x 1
  have hψ₁_inner : ∀ x y : ℕ → Ω, ⟪ψ₁ x, ψ₁ y⟫_ℝ = subsetKernel (scalarKernel H) u x y := by
    intro x y
    dsimp only [ψ₁]
    rw [inner_kerFun_one, kerFun_one_apply, scalarKernel_subsetSpace]
    exact subsetKernel_symm (posSemidef_scalarKernel (H := H)) u y x
  have hψ₁_dense : (Submodule.span ℝ (range ψ₁)).topologicalClosure = ⊤ := by
    have hspan :
        Submodule.span ℝ {z | ∃ (x : ℕ → Ω) (v : ℝ),
          RKHS.kerFun (SubsetSpace (posSemidef_scalarKernel (H := H)) u) x v = z} =
          Submodule.span ℝ (range ψ₁) := by
      refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
      · rintro _ ⟨x, v, rfl⟩
        have hv : RKHS.kerFun (SubsetSpace (posSemidef_scalarKernel (H := H)) u) x v =
            v • ψ₁ x := by
          have hsmul := (RKHS.kerFun
            (SubsetSpace (posSemidef_scalarKernel (H := H)) u) x).map_smul v (1 : ℝ)
          simpa [ψ₁] using hsmul
        rw [hv]
        exact Submodule.smul_mem _ v (Submodule.subset_span (mem_range_self x))
      · rintro _ ⟨x, rfl⟩
        exact Submodule.subset_span ⟨x, 1, rfl⟩
    have hdense := RKHS.kerFun_dense (H := SubsetSpace (posSemidef_scalarKernel (H := H)) u)
    rwa [hspan] at hdense
  let φ : (ℕ → Ω) →
      FinTensorProdSpace (𝕜 := ℝ) (fun _ : Fin u.card ↦ Ω) (fun _ : Fin u.card ↦ H) :=
    fun x ↦ RKHS.kerFun
      (FinTensorProdSpace (𝕜 := ℝ) (fun _ : Fin u.card ↦ Ω) (fun _ : Fin u.card ↦ H))
      (subsetProj u x) 1
  have hφ_inner : ∀ x y : ℕ → Ω, ⟪φ x, φ y⟫_ℝ = subsetKernel (scalarKernel H) u x y := by
    intro x y
    dsimp only [φ]
    rw [RKHS.inner_kerFun, RCLike.inner_apply, conj_trivial, one_mul, kerFun_apply,
      kernel_finTensorProdSpace, subsetKernel_def, ← Finset.prod_attach u,
      ← Finset.univ_eq_attach]
    refine Fintype.prod_equiv e
      (fun i ↦ RKHS.kernel H (subsetProj u y i) (subsetProj u x i) 1)
      (fun j : u ↦ scalarKernel H (x j.1) (y j.1)) fun i ↦ ?_
    rw [← scalarKernel_def]
    exact scalarKernel_symm (y (e i)) (x (e i))
  have hφ_dense : (Submodule.span ℝ (range φ)).topologicalClosure = ⊤ := by
    have hspan :
        Submodule.span ℝ {z | ∃ (p : Fin u.card → Ω) (v : ℝ),
          RKHS.kerFun
            (FinTensorProdSpace (𝕜 := ℝ) (fun _ : Fin u.card ↦ Ω) (fun _ : Fin u.card ↦ H))
            p v = z} =
          Submodule.span ℝ (range φ) := by
      refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
      · rintro _ ⟨p, v, rfl⟩
        have hex_x : ∃ x : ℕ → Ω, subsetProj u x = p := by
          by_cases hu : u = ∅
          · subst hu
            exact ⟨fun _ ↦ Classical.arbitrary Ω, funext fun i ↦ i.elim0⟩
          · obtain ⟨n₀, hn₀⟩ := Finset.nonempty_iff_ne_empty.mpr hu
            refine ⟨fun n ↦ if hn : n ∈ u then p (Finset.equivFin u ⟨n, hn⟩)
              else p (Finset.equivFin u ⟨n₀, hn₀⟩), funext fun i ↦ ?_⟩
            have hmem : ((Finset.equivFin u).symm i).1 ∈ u := ((Finset.equivFin u).symm i).2
            simp [subsetProj, hmem]
        obtain ⟨x, hx⟩ := hex_x
        have hv :
            RKHS.kerFun
              (FinTensorProdSpace (𝕜 := ℝ) (fun _ : Fin u.card ↦ Ω) (fun _ : Fin u.card ↦ H))
              p v = v • φ x := by
          rw [← hx]
          have hsmul := (RKHS.kerFun
            (FinTensorProdSpace (𝕜 := ℝ) (fun _ : Fin u.card ↦ Ω) (fun _ : Fin u.card ↦ H))
            (subsetProj u x)).map_smul v (1 : ℝ)
          simpa [φ] using hsmul
        rw [hv]
        exact Submodule.smul_mem _ v (Submodule.subset_span (mem_range_self x))
      · rintro _ ⟨x, rfl⟩
        exact Submodule.subset_span ⟨subsetProj u x, 1, rfl⟩
    have hdense := RKHS.kerFun_dense
      (H := FinTensorProdSpace (𝕜 := ℝ) (fun _ : Fin u.card ↦ Ω) (fun _ : Fin u.card ↦ H))
    rwa [hspan] at hdense
  exact (hk_u.kolmogorovEquiv ψ₁ hψ₁_inner hψ₁_dense).symm.trans
    (hk_u.kolmogorovEquiv φ hφ_inner hφ_dense)

omit [MeasurableSpace Ω] in
private lemma subsetEquivFinTensorProd_kerFun (u : Finset ℕ) (y : ℕ → Ω) :
    subsetEquivFinTensorProd u
        (RKHS.kerFun (SubsetSpace (posSemidef_scalarKernel (H := H)) u) y 1) =
      RKHS.kerFun (FinTensorProdSpace (𝕜 := ℝ) (fun _ : Fin u.card ↦ Ω)
        (fun _ : Fin u.card ↦ H)) (subsetProj u y) 1 := by
  let hk_u := posSemidef_subsetKernel (posSemidef_scalarKernel (H := H)) u
  dsimp only [subsetEquivFinTensorProd, LinearIsometryEquiv.trans_apply]
  have h1 := hk_u.kolmogorovEquiv_apply
    (fun x ↦ RKHS.kerFun (SubsetSpace (posSemidef_scalarKernel (H := H)) u) x 1)
    (fun x z ↦ by
      rw [inner_kerFun_one, kerFun_one_apply, scalarKernel_subsetSpace]
      exact subsetKernel_symm (posSemidef_scalarKernel (H := H)) u z x)
    (by
      have hspan :
          Submodule.span ℝ {z | ∃ (x : ℕ → Ω) (v : ℝ),
            RKHS.kerFun (SubsetSpace (posSemidef_scalarKernel (H := H)) u) x v = z} =
            Submodule.span ℝ (range fun x ↦
              RKHS.kerFun (SubsetSpace (posSemidef_scalarKernel (H := H)) u) x 1) := by
        refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
        · rintro _ ⟨x, v, rfl⟩
          have hv : RKHS.kerFun (SubsetSpace (posSemidef_scalarKernel (H := H)) u) x v =
              v • RKHS.kerFun (SubsetSpace (posSemidef_scalarKernel (H := H)) u) x 1 := by
            simpa using (RKHS.kerFun
              (SubsetSpace (posSemidef_scalarKernel (H := H)) u) x).map_smul v (1 : ℝ)
          rw [hv]
          exact Submodule.smul_mem _ v (Submodule.subset_span (mem_range_self x))
        · rintro _ ⟨x, rfl⟩
          exact Submodule.subset_span ⟨x, 1, rfl⟩
      have hdense := RKHS.kerFun_dense (H := SubsetSpace (posSemidef_scalarKernel (H := H)) u)
      rwa [hspan] at hdense) y
  have h2 := hk_u.kolmogorovEquiv_apply
    (fun x ↦ RKHS.kerFun
      (FinTensorProdSpace (𝕜 := ℝ) (fun _ : Fin u.card ↦ Ω) (fun _ : Fin u.card ↦ H))
      (subsetProj u x) 1)
    (fun x z ↦ by
      rw [RKHS.inner_kerFun, RCLike.inner_apply, conj_trivial, one_mul, kerFun_apply,
        kernel_finTensorProdSpace, subsetKernel_def, ← Finset.prod_attach u,
        ← Finset.univ_eq_attach]
      refine Fintype.prod_equiv (Finset.equivFin u).symm
        (fun i ↦ RKHS.kernel H (subsetProj u z i) (subsetProj u x i) 1)
        (fun j : u ↦ scalarKernel H (x j.1) (z j.1)) fun i ↦ ?_
      rw [← scalarKernel_def]
      exact scalarKernel_symm (z ((Finset.equivFin u).symm i)) (x ((Finset.equivFin u).symm i)))
    (by
      have hspan :
          Submodule.span ℝ {z | ∃ (p : Fin u.card → Ω) (v : ℝ),
            RKHS.kerFun
              (FinTensorProdSpace (𝕜 := ℝ) (fun _ : Fin u.card ↦ Ω) (fun _ : Fin u.card ↦ H))
              p v = z} =
            Submodule.span ℝ (range fun x ↦ RKHS.kerFun
              (FinTensorProdSpace (𝕜 := ℝ) (fun _ : Fin u.card ↦ Ω) (fun _ : Fin u.card ↦ H))
              (subsetProj u x) 1) := by
        refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
        · rintro _ ⟨p, v, rfl⟩
          have hex_x : ∃ x : ℕ → Ω, subsetProj u x = p := by
            by_cases hu : u = ∅
            · subst hu
              exact ⟨fun _ ↦ Classical.arbitrary Ω, funext fun i ↦ i.elim0⟩
            · obtain ⟨n₀, hn₀⟩ := Finset.nonempty_iff_ne_empty.mpr hu
              refine ⟨fun n ↦ if hn : n ∈ u then p (Finset.equivFin u ⟨n, hn⟩)
                else p (Finset.equivFin u ⟨n₀, hn₀⟩), funext fun i ↦ ?_⟩
              have hmem : ((Finset.equivFin u).symm i).1 ∈ u := ((Finset.equivFin u).symm i).2
              simp [subsetProj, hmem]
          obtain ⟨x, hx⟩ := hex_x
          have hv :
              RKHS.kerFun
                (FinTensorProdSpace (𝕜 := ℝ) (fun _ : Fin u.card ↦ Ω) (fun _ : Fin u.card ↦ H))
                p v = v • RKHS.kerFun
                  (FinTensorProdSpace (𝕜 := ℝ) (fun _ : Fin u.card ↦ Ω) (fun _ : Fin u.card ↦ H))
                  (subsetProj u x) 1 := by
            rw [← hx]
            simpa using (RKHS.kerFun
              (FinTensorProdSpace (𝕜 := ℝ) (fun _ : Fin u.card ↦ Ω) (fun _ : Fin u.card ↦ H))
              (subsetProj u x)).map_smul v (1 : ℝ)
          rw [hv]
          exact Submodule.smul_mem _ v (Submodule.subset_span (mem_range_self x))
        · rintro _ ⟨x, rfl⟩
          exact Submodule.subset_span ⟨subsetProj u x, 1, rfl⟩
      have hdense := RKHS.kerFun_dense
        (H := FinTensorProdSpace (𝕜 := ℝ) (fun _ : Fin u.card ↦ Ω) (fun _ : Fin u.card ↦ H))
      rwa [hspan] at hdense) y
  rw [← h1, LinearIsometryEquiv.symm_apply_apply, h2]

omit [MeasurableSpace Ω] in
@[simp]
theorem subsetEquivFinTensorProd_apply_coe (u : Finset ℕ)
    (f : SubsetSpace (posSemidef_scalarKernel (H := H)) u) (x : ℕ → Ω) :
    subsetEquivFinTensorProd u f (subsetProj u x) = f x := by
  let S₀ : Submodule ℝ (SubsetSpace (posSemidef_scalarKernel (H := H)) u) :=
    { carrier := {g | subsetEquivFinTensorProd u g (subsetProj u x) = g x}
      zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero, RKHS.coe_zero, Pi.zero_apply]
      add_mem' := fun {g₁ g₂} h₁ h₂ ↦ by
        change subsetEquivFinTensorProd u (g₁ + g₂) (subsetProj u x) = (g₁ + g₂) x
        rw [map_add, RKHS.coe_add, Pi.add_apply, RKHS.coe_add, Pi.add_apply, h₁, h₂]
      smul_mem' := fun c {g} hg ↦ by
        change subsetEquivFinTensorProd u (c • g) (subsetProj u x) = (c • g) x
        rw [map_smul, RKHS.coe_smul, Pi.smul_apply, RKHS.coe_smul, Pi.smul_apply, hg] }
  have hS₀_closed : IsClosed (S₀ : Set (SubsetSpace (posSemidef_scalarKernel (H := H)) u)) := by
    have hcont1 : Continuous fun g : SubsetSpace (posSemidef_scalarKernel (H := H)) u ↦
        subsetEquivFinTensorProd u g (subsetProj u x) :=
      (RKHS.continuous_eval_const (subsetProj u x)).comp (subsetEquivFinTensorProd u).continuous
    have hcont2 : Continuous fun g : SubsetSpace (posSemidef_scalarKernel (H := H)) u ↦ g x :=
      RKHS.continuous_eval_const x
    exact isClosed_eq hcont1 hcont2
  have hspan_le :
      Submodule.span ℝ {z | ∃ (y : ℕ → Ω) (v : ℝ),
        RKHS.kerFun (SubsetSpace (posSemidef_scalarKernel (H := H)) u) y v = z} ≤ S₀ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨y, v, rfl⟩
    have hv : RKHS.kerFun (SubsetSpace (posSemidef_scalarKernel (H := H)) u) y v =
        v • RKHS.kerFun (SubsetSpace (posSemidef_scalarKernel (H := H)) u) y 1 := by
      simpa using (RKHS.kerFun
        (SubsetSpace (posSemidef_scalarKernel (H := H)) u) y).map_smul v (1 : ℝ)
    rw [SetLike.mem_coe, hv]
    refine S₀.smul_mem v ?_
    change subsetEquivFinTensorProd u
      (RKHS.kerFun (SubsetSpace (posSemidef_scalarKernel (H := H)) u) y 1) (subsetProj u x) =
      (RKHS.kerFun (SubsetSpace (posSemidef_scalarKernel (H := H)) u) y 1) x
    rw [subsetEquivFinTensorProd_kerFun, kerFun_apply, kernel_finTensorProdSpace,
      kerFun_one_apply, scalarKernel_subsetSpace, subsetKernel_def,
      ← Finset.prod_attach u, ← Finset.univ_eq_attach]
    exact Fintype.prod_equiv (Finset.equivFin u).symm
      (fun i ↦ (RKHS.kernel H (subsetProj u x i) (subsetProj u y i)) 1)
      (fun j ↦ scalarKernel H (x j.1) (y j.1))
      fun _ ↦ (scalarKernel_def _ _).symm
  have htop : (⊤ : Submodule ℝ _) ≤ S₀ := by
    rw [← RKHS.kerFun_dense (H := SubsetSpace (posSemidef_scalarKernel (H := H)) u),
      ← hS₀_closed.submodule_topologicalClosure_eq]
    exact Submodule.topologicalClosure_mono hspan_le
  exact htop (Submodule.mem_top (x := f))

/-- Canonical continuous linear embedding
$S_u : H_u \to L^2(\Omega^{\mathbb{N}}, \mu^{\mathbb{N}})$ of the coordinate-subset RKHS
`SubsetSpace (posSemidef_scalarKernel) u`. -/
def subsetToInfiniteL2CLM (hL2 : ∀ f : H, MemLp (⇑f) 2 μ) (u : Finset ℕ) :
    SubsetSpace (posSemidef_scalarKernel (H := H)) u →L[ℝ]
      Lp ℝ 2 (infiniteProductMeasure μ) :=
  (Lp.compMeasurePreservingₗᵢ ℝ (subsetProj u)
      (measurePreserving_subsetProj u)).toContinuousLinearMap ∘L
    finTensorToLpCLM hL2 u.card ∘L
    (subsetEquivFinTensorProd u).toLinearIsometry.toContinuousLinearMap

/-- `subsetToInfiniteL2CLM hL2 u f` agrees `infiniteProductMeasure μ`-almost everywhere with
`⇑f`. -/
theorem coeFn_subsetToInfiniteL2CLM (hL2 : ∀ f : H, MemLp (⇑f) 2 μ) (u : Finset ℕ)
    (f : SubsetSpace (posSemidef_scalarKernel (H := H)) u) :
    (subsetToInfiniteL2CLM hL2 u f : (ℕ → Ω) → ℝ) =ᵐ[infiniteProductMeasure μ] ⇑f := by
  have h1 :
      (subsetToInfiniteL2CLM hL2 u f : (ℕ → Ω) → ℝ) =ᵐ[infiniteProductMeasure μ]
        (finTensorToLpCLM hL2 u.card (subsetEquivFinTensorProd u f) : (Fin u.card → Ω) → ℝ) ∘
          subsetProj u :=
    Lp.coeFn_compMeasurePreserving _ (measurePreserving_subsetProj u)
  have h2 := (measurePreserving_subsetProj u).quasiMeasurePreserving.ae
    (coeFn_finTensorToLpCLM hL2 u.card (subsetEquivFinTensorProd u f))
  filter_upwards [h1, h2] with x hx1 hx2
  rw [hx1, Function.comp_apply, hx2, subsetEquivFinTensorProd_apply_coe]

/-- Operator norm bound `‖subsetToInfiniteL2CLM hL2 u‖ ≤ ‖rkhsToL2CLM hL2‖ ^ u.card`. -/
theorem norm_subsetToInfiniteL2CLM_le (hL2 : ∀ f : H, MemLp (⇑f) 2 μ) (u : Finset ℕ) :
    ‖subsetToInfiniteL2CLM hL2 u‖ ≤ ‖rkhsToL2CLM hL2‖ ^ u.card := by
  dsimp only [subsetToInfiniteL2CLM]
  calc
    ‖_ ∘L _ ∘L _‖ ≤ ‖_‖ * ‖_ ∘L _‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (‖finTensorToLpCLM hL2 u.card‖ * ‖_‖) := by
        gcongr
        · exact LinearIsometry.norm_toContinuousLinearMap_le _
        · exact ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (‖rkhsToL2CLM hL2‖ ^ u.card * 1) := by
        gcongr
        · exact norm_finTensorToLpCLM_le hL2 u.card
        · exact LinearIsometry.norm_toContinuousLinearMap_le _
    _ = ‖rkhsToL2CLM hL2‖ ^ u.card := by ring

/-- If `rkhsToL2CLM hL2` is compact, then `subsetToInfiniteL2CLM hL2 u` is compact. -/
theorem isCompactOperator_subsetToInfiniteL2CLM (hL2 : ∀ f : H, MemLp (⇑f) 2 μ)
    (hS : IsCompactOperator ⇑(rkhsToL2CLM hL2)) (u : Finset ℕ) :
    IsCompactOperator ⇑(subsetToInfiniteL2CLM hL2 u) := by
  dsimp only [subsetToInfiniteL2CLM, ContinuousLinearMap.coe_comp]
  exact ((isCompactOperator_finTensorToLpCLM hL2 hS u.card).comp_clm _).clm_comp _

/-- Existence of a unit vector in `SubsetSpace` attaining squared $L^2$-norm strictly greater than
`(1 / 2) * ‖rkhsToL2CLM hL2‖ ^ (2 * u.card)` whenever `0 < ‖rkhsToL2CLM hL2‖` or `u = ∅`. -/
theorem exists_norm_sq_subsetToInfiniteL2CLM_gt (hL2 : ∀ f : H, MemLp (⇑f) 2 μ)
    (u : Finset ℕ) (hpos : 0 < ‖rkhsToL2CLM hL2‖ ∨ u = ∅) :
    ∃ f : SubsetSpace (posSemidef_scalarKernel (H := H)) u,
      ‖f‖ = 1 ∧ (1 / 2 : ℝ) * ‖rkhsToL2CLM hL2‖ ^ (2 * u.card) <
        ‖subsetToInfiniteL2CLM hL2 u f‖ ^ 2 := by
  have hempty :
      ∃ f : SubsetSpace (posSemidef_scalarKernel (H := H)) ∅,
        ‖f‖ = 1 ∧ (1 / 2 : ℝ) * ‖rkhsToL2CLM hL2‖ ^ (2 * (∅ : Finset ℕ).card) <
          ‖subsetToInfiniteL2CLM hL2 ∅ f‖ ^ 2 := by
    let v0 : Fin (∅ : Finset ℕ).card → H := fun i ↦ (Fin.cast Finset.card_empty i).elim0
    let f₀ : SubsetSpace (posSemidef_scalarKernel (H := H)) ∅ :=
      (subsetEquivFinTensorProd ∅).symm (finPureTensor (𝕜 := ℝ) v0)
    refine ⟨f₀, ?_, ?_⟩
    · rw [LinearIsometryEquiv.norm_map, norm_finPureTensor, Finset.prod_eq_one fun i _ ↦ i.elim0]
    · dsimp only [subsetToInfiniteL2CLM, ContinuousLinearMap.comp_apply,
        LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
      rw [LinearIsometry.norm_map, LinearIsometryEquiv.apply_symm_apply,
        norm_sq_finTensorToLpCLM_finPureTensor, Finset.prod_eq_one fun i _ ↦ i.elim0]
      simp only [Finset.card_empty, mul_zero, pow_zero, mul_one]
      norm_num
  rcases hpos with hS_pos | rfl
  · by_cases hu0 : u.card = 0
    · obtain rfl := Finset.card_eq_zero.mp hu0
      exact hempty
    · have hu_pos : 0 < u.card := Nat.pos_of_ne_zero hu0
      let r : ℝ := (1 / 2 : ℝ) ^ ((1 : ℝ) / (2 * (u.card : ℝ)))
      have hr_lt : r < 1 :=
        Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
      have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
      have hex : ∃ g : H, ‖g‖ = 1 ∧ r * ‖rkhsToL2CLM hL2‖ < ‖rkhsToL2CLM hL2 g‖ := by
        by_contra hno
        push Not at hno
        have hop : ‖rkhsToL2CLM hL2‖ ≤ r * ‖rkhsToL2CLM hL2‖ := by
          refine (rkhsToL2CLM hL2).opNorm_le_bound (by positivity) fun g ↦ ?_
          by_cases hg0 : g = 0
          · subst hg0; simp
          · have hgn : ‖g‖ ≠ 0 := norm_ne_zero_iff.mpr hg0
            have hunit : ‖‖g‖⁻¹ • g‖ = 1 := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hg0)),
                inv_mul_cancel₀ hgn]
            have hle := hno (‖g‖⁻¹ • g) hunit
            rw [map_smul, norm_smul, Real.norm_eq_abs,
              abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hg0))] at hle
            calc
              ‖rkhsToL2CLM hL2 g‖ = ‖g‖ * (‖g‖⁻¹ * ‖rkhsToL2CLM hL2 g‖) := by field_simp
              _ ≤ ‖g‖ * (r * ‖rkhsToL2CLM hL2‖) :=
                  mul_le_mul_of_nonneg_left hle (norm_nonneg _)
              _ = r * ‖rkhsToL2CLM hL2‖ * ‖g‖ := by ring
        nlinarith
      obtain ⟨g, hg1, hglt⟩ := hex
      let f₀ : SubsetSpace (posSemidef_scalarKernel (H := H)) u :=
        (subsetEquivFinTensorProd u).symm (finPureTensor (𝕜 := ℝ) (fun _ : Fin u.card ↦ g))
      refine ⟨f₀, ?_, ?_⟩
      · rw [LinearIsometryEquiv.norm_map, norm_finPureTensor, hg1, Finset.prod_const_one]
      · have hnorm_eq : ‖subsetToInfiniteL2CLM hL2 u f₀‖ ^ 2 =
            ‖rkhsToL2CLM hL2 g‖ ^ (2 * u.card) := by
          dsimp only [subsetToInfiniteL2CLM, ContinuousLinearMap.comp_apply,
            LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
          rw [LinearIsometry.norm_map, LinearIsometryEquiv.apply_symm_apply,
            norm_sq_finTensorToLpCLM_finPureTensor, Finset.prod_const, Finset.card_fin, ← pow_mul]
        have hr_pow : (r * ‖rkhsToL2CLM hL2‖) ^ (2 * u.card) =
            (1 / 2 : ℝ) * ‖rkhsToL2CLM hL2‖ ^ (2 * u.card) := by
          rw [mul_pow]
          congr 1
          have hexp : ((1 : ℝ) / (2 * (u.card : ℝ))) * ((2 * u.card : ℕ) : ℝ) = 1 := by
            push_cast
            have hne : (u.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hu0
            field_simp
          calc
            r ^ (2 * u.card) = ((1 / 2 : ℝ) ^ ((1 : ℝ) / (2 * (u.card : ℝ)))) ^
                (((2 * u.card : ℕ) : ℝ)) := by rw [Real.rpow_natCast]
            _ = (1 / 2 : ℝ) ^ (((1 : ℝ) / (2 * (u.card : ℝ))) * ((2 * u.card : ℕ) : ℝ)) := by
                rw [← Real.rpow_mul (by norm_num)]
            _ = 1 / 2 := by rw [hexp, Real.rpow_one]
        rw [hnorm_eq, ← hr_pow]
        exact pow_lt_pow_left₀ hglt (by positivity) (by omega)
  · exact hempty

/-- **ANOVA $L^2$-orthogonality of distinct coordinate subsets**: under `IsAnovaKernel H μ`,
for `u ≠ v`, the images of `SubsetSpace` in `Lp ℝ 2 (infiniteProductMeasure μ)` are orthogonal. -/
theorem inner_subsetToInfiniteL2CLM_eq_zero_of_ne (hL2 : ∀ f : H, MemLp (⇑f) 2 μ)
    (hA : IsAnovaKernel H μ) {u v : Finset ℕ} (huv : u ≠ v)
    (f : SubsetSpace (posSemidef_scalarKernel (H := H)) u)
    (g : SubsetSpace (posSemidef_scalarKernel (H := H)) v) :
    ⟪subsetToInfiniteL2CLM hL2 u f, subsetToInfiniteL2CLM hL2 v g⟫_ℝ = 0 := by
  have hex_coord : ∃ j : ℕ, (j ∈ u ∧ j ∉ v) ∨ (j ∉ u ∧ j ∈ v) := by
    by_contra hno
    push Not at hno
    exact huv (Finset.ext fun j ↦
      ⟨fun hju ↦ (hno j).1 hju, fun hjv ↦ by_contra fun hju ↦ (hno j).2 hju hjv⟩)
  suffices hker : ∀ (x y : ℕ → Ω),
      ⟪subsetToInfiniteL2CLM hL2 u
          (RKHS.kerFun (SubsetSpace (posSemidef_scalarKernel (H := H)) u) x 1),
        subsetToInfiniteL2CLM hL2 v
          (RKHS.kerFun (SubsetSpace (posSemidef_scalarKernel (H := H)) v) y 1)⟫_ℝ =
        0 by
    have hfixed_y : ∀ y : ℕ → Ω,
        ⟪subsetToInfiniteL2CLM hL2 u f,
          subsetToInfiniteL2CLM hL2 v
            (RKHS.kerFun (SubsetSpace (posSemidef_scalarKernel (H := H)) v) y 1)⟫_ℝ = 0 := by
      intro y
      let φ : SubsetSpace (posSemidef_scalarKernel (H := H)) u →L[ℝ] ℝ :=
        (innerSL ℝ (subsetToInfiniteL2CLM hL2 v
          (RKHS.kerFun (SubsetSpace (posSemidef_scalarKernel (H := H)) v) y 1))).comp
          (subsetToInfiniteL2CLM hL2 u)
      have hker_phi : ∀ (x : ℕ → Ω) (c : ℝ),
          φ (RKHS.kerFun (SubsetSpace (posSemidef_scalarKernel (H := H)) u) x c) = 0 := by
        intro x c
        have hsmul : RKHS.kerFun (SubsetSpace (posSemidef_scalarKernel (H := H)) u) x c =
            c • RKHS.kerFun (SubsetSpace (posSemidef_scalarKernel (H := H)) u) x 1 := by
          simpa using (RKHS.kerFun
            (SubsetSpace (posSemidef_scalarKernel (H := H)) u) x).map_smul c (1 : ℝ)
        rw [hsmul, map_smul, smul_eq_mul]
        have h1 : φ (RKHS.kerFun (SubsetSpace (posSemidef_scalarKernel (H := H)) u) x 1) = 0 := by
          change ⟪subsetToInfiniteL2CLM hL2 v
              (RKHS.kerFun (SubsetSpace (posSemidef_scalarKernel (H := H)) v) y 1),
            subsetToInfiniteL2CLM hL2 u
              (RKHS.kerFun (SubsetSpace (posSemidef_scalarKernel (H := H)) u) x 1)⟫_ℝ = 0
          rw [real_inner_comm]
          exact hker x y
        rw [h1, mul_zero]
      have hsub : Submodule.span ℝ {z | ∃ (x : ℕ → Ω) (c : ℝ),
          RKHS.kerFun (SubsetSpace (posSemidef_scalarKernel (H := H)) u) x c = z} ≤ φ.ker := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨x, c, rfl⟩
        exact hker_phi x c
      have htop : (⊤ : Submodule ℝ _) ≤ φ.ker := by
        rw [← RKHS.kerFun_dense (H := SubsetSpace (posSemidef_scalarKernel (H := H)) u),
          ← φ.isClosed_ker.submodule_topologicalClosure_eq]
        exact Submodule.topologicalClosure_mono hsub
      have hmem := htop (Submodule.mem_top (x := f))
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hmem
      change ⟪subsetToInfiniteL2CLM hL2 v
          (RKHS.kerFun (SubsetSpace (posSemidef_scalarKernel (H := H)) v) y 1),
        subsetToInfiniteL2CLM hL2 u f⟫_ℝ = 0 at hmem
      rwa [real_inner_comm]
    let ψ : SubsetSpace (posSemidef_scalarKernel (H := H)) v →L[ℝ] ℝ :=
      (innerSL ℝ (subsetToInfiniteL2CLM hL2 u f)).comp (subsetToInfiniteL2CLM hL2 v)
    have hsub_v : Submodule.span ℝ {z | ∃ (y : ℕ → Ω) (c : ℝ),
        RKHS.kerFun (SubsetSpace (posSemidef_scalarKernel (H := H)) v) y c = z} ≤ ψ.ker := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨y, c, rfl⟩
      have hsmul : RKHS.kerFun (SubsetSpace (posSemidef_scalarKernel (H := H)) v) y c =
          c • RKHS.kerFun (SubsetSpace (posSemidef_scalarKernel (H := H)) v) y 1 := by
        simpa using (RKHS.kerFun
          (SubsetSpace (posSemidef_scalarKernel (H := H)) v) y).map_smul c (1 : ℝ)
      rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hsmul, map_smul,
        smul_eq_mul]
      change c * ⟪subsetToInfiniteL2CLM hL2 u f,
          subsetToInfiniteL2CLM hL2 v
            (RKHS.kerFun (SubsetSpace (posSemidef_scalarKernel (H := H)) v) y 1)⟫_ℝ = 0
      rw [hfixed_y y, mul_zero]
    have htop_v : (⊤ : Submodule ℝ _) ≤ ψ.ker := by
      rw [← RKHS.kerFun_dense (H := SubsetSpace (posSemidef_scalarKernel (H := H)) v),
        ← ψ.isClosed_ker.submodule_topologicalClosure_eq]
      exact Submodule.topologicalClosure_mono hsub_v
    have hmem_v := htop_v (Submodule.mem_top (x := g))
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hmem_v
    exact hmem_v
  intro x y
  have hfeat_u : ∀ z : ℕ → Ω,
      RKHS.kerFun (SubsetSpace (posSemidef_scalarKernel (H := H)) u) x 1 z =
        subsetKernel (scalarKernel H) u x z := by
    intro z
    rw [kerFun_one_apply, scalarKernel_subsetSpace,
      subsetKernel_symm (posSemidef_scalarKernel (H := H)) u z x]
  have hfeat_v : ∀ z : ℕ → Ω,
      RKHS.kerFun (SubsetSpace (posSemidef_scalarKernel (H := H)) v) y 1 z =
        subsetKernel (scalarKernel H) v y z := by
    intro z
    rw [kerFun_one_apply, scalarKernel_subsetSpace,
      subsetKernel_symm (posSemidef_scalarKernel (H := H)) v z y]
  obtain ⟨j, ⟨hju, hjv⟩ | ⟨hju, hjv⟩⟩ := hex_coord
  · let I : Finset ℕ := u ∪ v
    have hjI : j ∈ I := Finset.mem_union_left v hju
    let j₀ : I := ⟨j, hjI⟩
    let mp1 :
        MeasurePreserving I.restrict (infiniteProductMeasure μ) (Measure.pi fun _ : I ↦ μ) := by
      rw [infiniteProductMeasure_def]
      exact ⟨I.measurable_restrict, Measure.infinitePi_map_restrict (fun _ : ℕ ↦ μ)⟩
    let mp2 := TauCeti.measurePreserving_piSplitAt (fun _ : I ↦ μ) j₀
    let Φ : (ℕ → Ω) → Ω × ({i : I // i ≠ j₀} → Ω) := (Equiv.piSplitAt j₀ fun _ : I ↦ Ω) ∘ I.restrict
    have hmp : MeasurePreserving Φ (infiniteProductMeasure μ)
        (μ.prod (Measure.pi fun _ : {i : I // i ≠ j₀} ↦ μ)) :=
      mp2.comp mp1
    let g_rest : ({i : I // i ≠ j₀} → Ω) → ℝ := fun w ↦
      (∏ r : u.erase j, scalarKernel H (x r.1)
        (w ⟨⟨r.1, Finset.mem_union_left v (Finset.mem_of_mem_erase r.2)⟩,
          fun h ↦ (Finset.ne_of_mem_erase r.2) (congrArg Subtype.val h)⟩)) *
      (∏ r : v, scalarKernel H (y r.1)
        (w ⟨⟨r.1, Finset.mem_union_right u r.2⟩,
          fun h ↦ by
            have hrj : r.1 = j := congrArg Subtype.val h
            exact hjv (hrj ▸ r.2)⟩))
    have hfactor : ∀ z : ℕ → Ω,
        subsetKernel (scalarKernel H) v y z * subsetKernel (scalarKernel H) u x z =
          scalarKernel H (x j) (z j) * g_rest (Φ z).2 := by
      intro z
      have hu_split : subsetKernel (scalarKernel H) u x z =
          scalarKernel H (x j) (z j) *
            ∏ r : u.erase j, scalarKernel H (x r.1) (z r.1) := by
        rw [subsetKernel_def, ← Finset.mul_prod_erase u _ hju,
          ← Finset.prod_coe_sort (u.erase j) (fun r ↦ scalarKernel H (x r) (z r))]
      rw [hu_split, subsetKernel_def,
        ← Finset.prod_coe_sort v (fun r ↦ scalarKernel H (y r) (z r))]
      dsimp only [g_rest, Φ, Function.comp_apply]
      unfold Equiv.piSplitAt
      simp only [Equiv.coe_fn_mk, Finset.restrict]
      ring
    rw [L2.inner_def]
    have hae : (fun z : ℕ → Ω ↦
        ⟪subsetToInfiniteL2CLM hL2 u
            (RKHS.kerFun (SubsetSpace (posSemidef_scalarKernel (H := H)) u) x 1) z,
          subsetToInfiniteL2CLM hL2 v
            (RKHS.kerFun (SubsetSpace (posSemidef_scalarKernel (H := H)) v) y 1) z⟫_ℝ) =ᵐ[
          infiniteProductMeasure μ]
        fun z : ℕ → Ω ↦ scalarKernel H (x j) (z j) * g_rest (Φ z).2 := by
      filter_upwards [coeFn_subsetToInfiniteL2CLM hL2 u
          (RKHS.kerFun (SubsetSpace (posSemidef_scalarKernel (H := H)) u) x 1),
        coeFn_subsetToInfiniteL2CLM hL2 v
          (RKHS.kerFun (SubsetSpace (posSemidef_scalarKernel (H := H)) v) y 1)] with z hzu hzv
      rw [hzu, hzv, RCLike.inner_apply, conj_trivial, hfeat_u, hfeat_v, hfactor]
    rw [integral_congr_ae hae]
    have hker_meas : ∀ (s : Ω) (idx : {i : I // i ≠ j₀}),
        AEStronglyMeasurable
          (fun p : Ω × ({i : I // i ≠ j₀} → Ω) ↦ scalarKernel H s (p.2 idx))
          (μ.prod (Measure.pi fun _ : {i : I // i ≠ j₀} ↦ μ)) := fun s idx ↦ by
      have hm1 : AEStronglyMeasurable (fun t : Ω ↦ scalarKernel H s t) μ := by
        have hfun : (fun t : Ω ↦ scalarKernel H s t) = ⇑(RKHS.kerFun H s 1) := by
          ext t
          rw [kerFun_one_apply, scalarKernel_symm]
        rw [hfun]
        exact (hL2 (RKHS.kerFun H s 1)).aestronglyMeasurable
      have hm2 : AEStronglyMeasurable (fun w : {i : I // i ≠ j₀} → Ω ↦ scalarKernel H s (w idx))
          (Measure.pi fun _ : {i : I // i ≠ j₀} ↦ μ) :=
        hm1.comp_quasiMeasurePreserving
          (measurePreserving_eval (fun _ : {i : I // i ≠ j₀} ↦ μ) idx).quasiMeasurePreserving
      exact hm2.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    have hg_meas : AEStronglyMeasurable
        (fun p : Ω × ({i : I // i ≠ j₀} → Ω) ↦ scalarKernel H (x j) p.1 * g_rest p.2)
        (μ.prod (Measure.pi fun _ : {i : I // i ≠ j₀} ↦ μ)) := by
      have hm_head1 : AEStronglyMeasurable (fun t : Ω ↦ scalarKernel H (x j) t) μ := by
        have hfun : (fun t : Ω ↦ scalarKernel H (x j) t) = ⇑(RKHS.kerFun H (x j) 1) := by
          ext t
          rw [kerFun_one_apply, scalarKernel_symm]
        rw [hfun]
        exact (hL2 (RKHS.kerFun H (x j) 1)).aestronglyMeasurable
      have hm_head : AEStronglyMeasurable
          (fun p : Ω × ({i : I // i ≠ j₀} → Ω) ↦ scalarKernel H (x j) p.1)
          (μ.prod (Measure.pi fun _ : {i : I // i ≠ j₀} ↦ μ)) :=
        hm_head1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
      have hm_u : AEStronglyMeasurable
          (fun p : Ω × ({i : I // i ≠ j₀} → Ω) ↦
            ∏ r : u.erase j, scalarKernel H (x r.1)
              (p.2 ⟨⟨r.1, Finset.mem_union_left v (Finset.mem_of_mem_erase r.2)⟩,
                fun h ↦ (Finset.ne_of_mem_erase r.2) (congrArg Subtype.val h)⟩))
          (μ.prod (Measure.pi fun _ : {i : I // i ≠ j₀} ↦ μ)) :=
        Finset.aestronglyMeasurable_fun_prod Finset.univ fun r _ ↦ hker_meas (x r.1) _
      have hm_v : AEStronglyMeasurable
          (fun p : Ω × ({i : I // i ≠ j₀} → Ω) ↦
            ∏ r : v, scalarKernel H (y r.1)
              (p.2 ⟨⟨r.1, Finset.mem_union_right u r.2⟩,
                fun h ↦ by
                  have hrj : r.1 = j := congrArg Subtype.val h
                  exact hjv (hrj ▸ r.2)⟩))
          (μ.prod (Measure.pi fun _ : {i : I // i ≠ j₀} ↦ μ)) :=
        Finset.aestronglyMeasurable_fun_prod Finset.univ fun r _ ↦ hker_meas (y r.1) _
      exact hm_head.mul (hm_u.mul hm_v)
    have hprod_eq :
        (∫ z : ℕ → Ω, scalarKernel H (x j) (z j) * g_rest (Φ z).2 ∂infiniteProductMeasure μ) =
          ∫ p : Ω × ({i : I // i ≠ j₀} → Ω), scalarKernel H (x j) p.1 * g_rest p.2
            ∂(μ.prod (Measure.pi fun _ : {i : I // i ≠ j₀} ↦ μ)) := by
      have him := integral_map hmp.measurable.aemeasurable
        (by rwa [hmp.map_eq])
      rw [hmp.map_eq] at him
      exact him.symm
    rw [hprod_eq, integral_prod_mul,
      (isAnovaKernel_iff_forall_scalarKernel_integral_eq_zero hL2).mp hA (x j), zero_mul]
  · rw [real_inner_comm]
    let I : Finset ℕ := u ∪ v
    have hjI : j ∈ I := Finset.mem_union_right u hjv
    let j₀ : I := ⟨j, hjI⟩
    let mp1 :
        MeasurePreserving I.restrict (infiniteProductMeasure μ) (Measure.pi fun _ : I ↦ μ) := by
      rw [infiniteProductMeasure_def]
      exact ⟨I.measurable_restrict, Measure.infinitePi_map_restrict (fun _ : ℕ ↦ μ)⟩
    let mp2 := TauCeti.measurePreserving_piSplitAt (fun _ : I ↦ μ) j₀
    let Φ : (ℕ → Ω) → Ω × ({i : I // i ≠ j₀} → Ω) := (Equiv.piSplitAt j₀ fun _ : I ↦ Ω) ∘ I.restrict
    have hmp : MeasurePreserving Φ (infiniteProductMeasure μ)
        (μ.prod (Measure.pi fun _ : {i : I // i ≠ j₀} ↦ μ)) :=
      mp2.comp mp1
    let g_rest : ({i : I // i ≠ j₀} → Ω) → ℝ := fun w ↦
      (∏ r : v.erase j, scalarKernel H (y r.1)
        (w ⟨⟨r.1, Finset.mem_union_right u (Finset.mem_of_mem_erase r.2)⟩,
          fun h ↦ (Finset.ne_of_mem_erase r.2) (congrArg Subtype.val h)⟩)) *
      (∏ r : u, scalarKernel H (x r.1)
        (w ⟨⟨r.1, Finset.mem_union_left v r.2⟩,
          fun h ↦ by
            have hrj : r.1 = j := congrArg Subtype.val h
            exact hju (hrj ▸ r.2)⟩))
    have hfactor : ∀ z : ℕ → Ω,
        subsetKernel (scalarKernel H) u x z * subsetKernel (scalarKernel H) v y z =
          scalarKernel H (y j) (z j) * g_rest (Φ z).2 := by
      intro z
      have hv_split : subsetKernel (scalarKernel H) v y z =
          scalarKernel H (y j) (z j) *
            ∏ r : v.erase j, scalarKernel H (y r.1) (z r.1) := by
        rw [subsetKernel_def, ← Finset.mul_prod_erase v _ hjv,
          ← Finset.prod_coe_sort (v.erase j) (fun r ↦ scalarKernel H (y r) (z r))]
      rw [hv_split, subsetKernel_def,
        ← Finset.prod_coe_sort u (fun r ↦ scalarKernel H (x r) (z r))]
      dsimp only [g_rest, Φ, Function.comp_apply]
      unfold Equiv.piSplitAt
      simp only [Equiv.coe_fn_mk, Finset.restrict]
      ring
    rw [L2.inner_def]
    have hae : (fun z : ℕ → Ω ↦
        ⟪subsetToInfiniteL2CLM hL2 v
            (RKHS.kerFun (SubsetSpace (posSemidef_scalarKernel (H := H)) v) y 1) z,
          subsetToInfiniteL2CLM hL2 u
            (RKHS.kerFun (SubsetSpace (posSemidef_scalarKernel (H := H)) u) x 1) z⟫_ℝ) =ᵐ[
          infiniteProductMeasure μ]
        fun z : ℕ → Ω ↦ scalarKernel H (y j) (z j) * g_rest (Φ z).2 := by
      filter_upwards [coeFn_subsetToInfiniteL2CLM hL2 u
          (RKHS.kerFun (SubsetSpace (posSemidef_scalarKernel (H := H)) u) x 1),
        coeFn_subsetToInfiniteL2CLM hL2 v
          (RKHS.kerFun (SubsetSpace (posSemidef_scalarKernel (H := H)) v) y 1)] with z hzu hzv
      rw [hzu, hzv, RCLike.inner_apply, conj_trivial, hfeat_u, hfeat_v, hfactor]
    rw [integral_congr_ae hae]
    have hker_meas : ∀ (s : Ω) (idx : {i : I // i ≠ j₀}),
        AEStronglyMeasurable
          (fun p : Ω × ({i : I // i ≠ j₀} → Ω) ↦ scalarKernel H s (p.2 idx))
          (μ.prod (Measure.pi fun _ : {i : I // i ≠ j₀} ↦ μ)) := fun s idx ↦ by
      have hm1 : AEStronglyMeasurable (fun t : Ω ↦ scalarKernel H s t) μ := by
        have hfun : (fun t : Ω ↦ scalarKernel H s t) = ⇑(RKHS.kerFun H s 1) := by
          ext t
          rw [kerFun_one_apply, scalarKernel_symm]
        rw [hfun]
        exact (hL2 (RKHS.kerFun H s 1)).aestronglyMeasurable
      have hm2 : AEStronglyMeasurable (fun w : {i : I // i ≠ j₀} → Ω ↦ scalarKernel H s (w idx))
          (Measure.pi fun _ : {i : I // i ≠ j₀} ↦ μ) :=
        hm1.comp_quasiMeasurePreserving
          (measurePreserving_eval (fun _ : {i : I // i ≠ j₀} ↦ μ) idx).quasiMeasurePreserving
      exact hm2.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    have hg_meas : AEStronglyMeasurable
        (fun p : Ω × ({i : I // i ≠ j₀} → Ω) ↦ scalarKernel H (y j) p.1 * g_rest p.2)
        (μ.prod (Measure.pi fun _ : {i : I // i ≠ j₀} ↦ μ)) := by
      have hm_head1 : AEStronglyMeasurable (fun t : Ω ↦ scalarKernel H (y j) t) μ := by
        have hfun : (fun t : Ω ↦ scalarKernel H (y j) t) = ⇑(RKHS.kerFun H (y j) 1) := by
          ext t
          rw [kerFun_one_apply, scalarKernel_symm]
        rw [hfun]
        exact (hL2 (RKHS.kerFun H (y j) 1)).aestronglyMeasurable
      have hm_head : AEStronglyMeasurable
          (fun p : Ω × ({i : I // i ≠ j₀} → Ω) ↦ scalarKernel H (y j) p.1)
          (μ.prod (Measure.pi fun _ : {i : I // i ≠ j₀} ↦ μ)) :=
        hm_head1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
      have hm_v : AEStronglyMeasurable
          (fun p : Ω × ({i : I // i ≠ j₀} → Ω) ↦
            ∏ r : v.erase j, scalarKernel H (y r.1)
              (p.2 ⟨⟨r.1, Finset.mem_union_right u (Finset.mem_of_mem_erase r.2)⟩,
                fun h ↦ (Finset.ne_of_mem_erase r.2) (congrArg Subtype.val h)⟩))
          (μ.prod (Measure.pi fun _ : {i : I // i ≠ j₀} ↦ μ)) :=
        Finset.aestronglyMeasurable_fun_prod Finset.univ fun r _ ↦ hker_meas (y r.1) _
      have hm_u : AEStronglyMeasurable
          (fun p : Ω × ({i : I // i ≠ j₀} → Ω) ↦
            ∏ r : u, scalarKernel H (x r.1)
              (p.2 ⟨⟨r.1, Finset.mem_union_left v r.2⟩,
                fun h ↦ by
                  have hrj : r.1 = j := congrArg Subtype.val h
                  exact hju (hrj ▸ r.2)⟩))
          (μ.prod (Measure.pi fun _ : {i : I // i ≠ j₀} ↦ μ)) :=
        Finset.aestronglyMeasurable_fun_prod Finset.univ fun r _ ↦ hker_meas (x r.1) _
      exact hm_head.mul (hm_v.mul hm_u)
    have hprod_eq :
        (∫ z : ℕ → Ω, scalarKernel H (y j) (z j) * g_rest (Φ z).2 ∂infiniteProductMeasure μ) =
          ∫ p : Ω × ({i : I // i ≠ j₀} → Ω), scalarKernel H (y j) p.1 * g_rest p.2
            ∂(μ.prod (Measure.pi fun _ : {i : I // i ≠ j₀} ↦ μ)) := by
      have him := integral_map hmp.measurable.aemeasurable
        (by rwa [hmp.map_eq])
      rw [hmp.map_eq] at him
      exact him.symm
    rw [hprod_eq, integral_prod_mul,
      (isAnovaKernel_iff_forall_scalarKernel_integral_eq_zero hL2).mp hA (y j), zero_mul]

private noncomputable def tensorSliceLeft {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [RKHS ℝ H₁ Ω ℝ]
    {X₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    [RKHS ℝ H₂ X₂ ℝ] (F : TensorProdSpace H₁ H₂) (x₂ : X₂) : H₁ :=
  (InnerProductSpace.toDual ℝ H₁).symm
    { toLinearMap :=
        { toFun := fun h ↦ ⟪F, pureTensor h (RKHS.kerFun H₂ x₂ 1)⟫_ℝ
          map_add' := fun h₁ h₂ ↦ by
            have hadd : pureTensor (h₁ + h₂) (RKHS.kerFun H₂ x₂ 1) =
                pureTensor h₁ (RKHS.kerFun H₂ x₂ 1) + pureTensor h₂ (RKHS.kerFun H₂ x₂ 1) := by
              refine RKHS.ext fun p ↦ ?_
              simp [pureTensor_apply, add_mul]
            rw [hadd, inner_add_right]
          map_smul' := fun c h ↦ by
            have hsmul : pureTensor (c • h) (RKHS.kerFun H₂ x₂ 1) =
                c • pureTensor h (RKHS.kerFun H₂ x₂ 1) := by
              refine RKHS.ext fun p ↦ ?_
              rw [pureTensor_apply, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul,
                RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, pureTensor_apply, mul_assoc]
            rw [hsmul, real_inner_smul_right, RingHom.id_apply, smul_eq_mul] }
      cont := by
        refine AddMonoidHomClass.continuous_of_bound
          ({ toFun := fun h ↦ ⟪F, pureTensor h (RKHS.kerFun H₂ x₂ 1)⟫_ℝ
             map_add' := fun h₁ h₂ ↦ by
               have hadd : pureTensor (h₁ + h₂) (RKHS.kerFun H₂ x₂ 1) =
                   pureTensor h₁ (RKHS.kerFun H₂ x₂ 1) + pureTensor h₂ (RKHS.kerFun H₂ x₂ 1) := by
                 refine RKHS.ext fun p ↦ ?_
                 simp [pureTensor_apply, add_mul]
               rw [hadd, inner_add_right]
             map_smul' := fun c h ↦ by
               have hsmul : pureTensor (c • h) (RKHS.kerFun H₂ x₂ 1) =
                   c • pureTensor h (RKHS.kerFun H₂ x₂ 1) := by
                 refine RKHS.ext fun p ↦ ?_
                 rw [pureTensor_apply, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul,
                   RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, pureTensor_apply, mul_assoc]
               rw [hsmul, real_inner_smul_right, RingHom.id_apply, smul_eq_mul] } : H₁ →ₗ[ℝ] ℝ)
          (‖F‖ * ‖RKHS.kerFun H₂ x₂ 1‖) fun h ↦ ?_
        rw [Real.norm_eq_abs]
        calc
          |⟪F, pureTensor h (RKHS.kerFun H₂ x₂ 1)⟫_ℝ|
            ≤ ‖F‖ * ‖pureTensor h (RKHS.kerFun H₂ x₂ 1)‖ := abs_real_inner_le_norm _ _
          _ = ‖F‖ * (‖h‖ * ‖RKHS.kerFun H₂ x₂ 1‖) := by rw [norm_pureTensor]
          _ = ‖F‖ * ‖RKHS.kerFun H₂ x₂ 1‖ * ‖h‖ := by ring }

omit [Nonempty Ω] [MeasurableSpace Ω] in
private lemma pureTensor_kerFun_one {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [RKHS ℝ H₁ Ω ℝ]
    {X₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    [RKHS ℝ H₂ X₂ ℝ] (x₁ : Ω) (x₂ : X₂) :
    pureTensor (RKHS.kerFun H₁ x₁ 1) (RKHS.kerFun H₂ x₂ 1) =
      RKHS.kerFun (TensorProdSpace H₁ H₂) (x₁, x₂) 1 := by
  refine RKHS.ext fun p ↦ ?_
  rw [pureTensor_apply, RKHS.kerFun_apply, RKHS.kerFun_apply, RKHS.kerFun_apply,
    RKHS.kernel_tensorProdSpace]

omit [Nonempty Ω] [MeasurableSpace Ω] in
private lemma tensorSliceLeft_apply {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [RKHS ℝ H₁ Ω ℝ]
    {X₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    [RKHS ℝ H₂ X₂ ℝ] (F : TensorProdSpace H₁ H₂) (x₂ : X₂) (x₁ : Ω) :
    tensorSliceLeft F x₂ x₁ = F (x₁, x₂) := by
  have h1 : ⟪tensorSliceLeft F x₂, RKHS.kerFun H₁ x₁ 1⟫_ℝ =
      ⟪F, pureTensor (RKHS.kerFun H₁ x₁ 1) (RKHS.kerFun H₂ x₂ 1)⟫_ℝ :=
    InnerProductSpace.toDual_symm_apply
  rw [← inner_kerFun_one (tensorSliceLeft F x₂) x₁, h1, pureTensor_kerFun_one, inner_kerFun_one]

private noncomputable def tensorSliceRight {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [RKHS ℝ H₁ Ω ℝ]
    {X₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    [RKHS ℝ H₂ X₂ ℝ] (F : TensorProdSpace H₁ H₂) (x₁ : Ω) : H₂ :=
  (InnerProductSpace.toDual ℝ H₂).symm
    { toLinearMap :=
        { toFun := fun g ↦ ⟪F, pureTensor (RKHS.kerFun H₁ x₁ 1) g⟫_ℝ
          map_add' := fun g₁ g₂ ↦ by
            have hadd : pureTensor (RKHS.kerFun H₁ x₁ 1) (g₁ + g₂) =
                pureTensor (RKHS.kerFun H₁ x₁ 1) g₁ + pureTensor (RKHS.kerFun H₁ x₁ 1) g₂ := by
              refine RKHS.ext fun p ↦ ?_
              simp [pureTensor_apply, mul_add]
            rw [hadd, inner_add_right]
          map_smul' := fun c g ↦ by
            have hsmul : pureTensor (RKHS.kerFun H₁ x₁ 1) (c • g) =
                c • pureTensor (RKHS.kerFun H₁ x₁ 1) g := by
              refine RKHS.ext fun p ↦ ?_
              rw [pureTensor_apply, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul,
                RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, pureTensor_apply, mul_left_comm]
            rw [hsmul, real_inner_smul_right, RingHom.id_apply, smul_eq_mul] }
      cont := by
        refine AddMonoidHomClass.continuous_of_bound
          ({ toFun := fun g ↦ ⟪F, pureTensor (RKHS.kerFun H₁ x₁ 1) g⟫_ℝ
             map_add' := fun g₁ g₂ ↦ by
               have hadd : pureTensor (RKHS.kerFun H₁ x₁ 1) (g₁ + g₂) =
                   pureTensor (RKHS.kerFun H₁ x₁ 1) g₁ + pureTensor (RKHS.kerFun H₁ x₁ 1) g₂ := by
                 refine RKHS.ext fun p ↦ ?_
                 simp [pureTensor_apply, mul_add]
               rw [hadd, inner_add_right]
             map_smul' := fun c g ↦ by
               have hsmul : pureTensor (RKHS.kerFun H₁ x₁ 1) (c • g) =
                   c • pureTensor (RKHS.kerFun H₁ x₁ 1) g := by
                 refine RKHS.ext fun p ↦ ?_
                 rw [pureTensor_apply, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul,
                   RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, pureTensor_apply, mul_left_comm]
               rw [hsmul, real_inner_smul_right, RingHom.id_apply, smul_eq_mul] } : H₂ →ₗ[ℝ] ℝ)
          (‖F‖ * ‖RKHS.kerFun H₁ x₁ 1‖) fun g ↦ ?_
        rw [Real.norm_eq_abs]
        calc
          |⟪F, pureTensor (RKHS.kerFun H₁ x₁ 1) g⟫_ℝ|
            ≤ ‖F‖ * ‖pureTensor (RKHS.kerFun H₁ x₁ 1) g‖ := abs_real_inner_le_norm _ _
          _ = ‖F‖ * (‖RKHS.kerFun H₁ x₁ 1‖ * ‖g‖) := by rw [norm_pureTensor]
          _ = ‖F‖ * ‖RKHS.kerFun H₁ x₁ 1‖ * ‖g‖ := by ring }

omit [Nonempty Ω] [MeasurableSpace Ω] in
private lemma tensorSliceRight_apply {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [RKHS ℝ H₁ Ω ℝ]
    {X₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    [RKHS ℝ H₂ X₂ ℝ] (F : TensorProdSpace H₁ H₂) (x₁ : Ω) (x₂ : X₂) :
    tensorSliceRight F x₁ x₂ = F (x₁, x₂) := by
  have h1 : ⟪tensorSliceRight F x₁, RKHS.kerFun H₂ x₂ 1⟫_ℝ =
      ⟪F, pureTensor (RKHS.kerFun H₁ x₁ 1) (RKHS.kerFun H₂ x₂ 1)⟫_ℝ :=
    InnerProductSpace.toDual_symm_apply
  rw [← inner_kerFun_one (tensorSliceRight F x₁) x₂, h1, pureTensor_kerFun_one, inner_kerFun_one]

private def finHeadTailEquiv {d : ℕ} (X : Fin (d + 1) → Type*) :
    (∀ i, X i) ≃ X 0 × (∀ i : Fin d, X i.succ) where
  toFun x := (x 0, fun i : Fin d ↦ x i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv x := funext fun i ↦
    Fin.cases (rfl : x 0 = x 0) (fun j ↦ (rfl : x j.succ = x j.succ)) i
  right_inv _ := Prod.ext rfl (funext fun _ ↦ rfl)

private noncomputable def finTensorSuccEquivLocal (d : ℕ) :
    FinTensorProdSpace (𝕜 := ℝ) (fun _ : Fin (d + 1) ↦ Ω) (fun _ : Fin (d + 1) ↦ H) ≃ₗᵢ[ℝ]
      TensorProdSpace H (FinTensorProdSpace (𝕜 := ℝ) (fun _ : Fin d ↦ Ω) (fun _ : Fin d ↦ H)) :=
  pullbackSpaceEquivOfEquiv
    (H := TensorProdSpace H (FinTensorProdSpace (𝕜 := ℝ) (fun _ : Fin d ↦ Ω) (fun _ : Fin d ↦ H)))
    (finHeadTailEquiv (fun _ : Fin (d + 1) ↦ Ω))

/-- If `rkhsToL2CLM hL2` is injective, then `subsetToInfiniteL2CLM hL2 u` is injective for every
`u : Finset ℕ`. -/
theorem injective_subsetToInfiniteL2CLM (hL2 : ∀ f : H, MemLp (⇑f) 2 μ)
    (hS_inj : Function.Injective (rkhsToL2CLM hL2)) (u : Finset ℕ) :
    Function.Injective (subsetToInfiniteL2CLM hL2 u) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  have hΨ_ae :
      (⇑(subsetEquivFinTensorProd u f) : (Fin u.card → Ω) → ℝ) =ᵐ[
        Measure.pi fun _ : Fin u.card ↦ μ] 0 := by
    have h0 : (finTensorToLpCLM hL2 u.card (subsetEquivFinTensorProd u f) :
        (Fin u.card → Ω) → ℝ) =ᵐ[Measure.pi fun _ : Fin u.card ↦ μ] 0 := by
      have hpush : Lp.compMeasurePreservingₗᵢ ℝ (subsetProj u) (measurePreserving_subsetProj u)
          (finTensorToLpCLM hL2 u.card (subsetEquivFinTensorProd u f)) = 0 := hf
      have hnorm0 : ‖finTensorToLpCLM hL2 u.card (subsetEquivFinTensorProd u f)‖ = 0 := by
        rw [← (Lp.compMeasurePreservingₗᵢ ℝ (subsetProj u)
          (measurePreserving_subsetProj u)).norm_map, hpush, norm_zero]
      rw [norm_eq_zero.mp hnorm0]
      exact Lp.coeFn_zero ℝ 2 (Measure.pi fun _ : Fin u.card ↦ μ)
    exact (coeFn_finTensorToLpCLM hL2 u.card (subsetEquivFinTensorProd u f)).symm.trans h0
  suffices hfin_inj : ∀ (d : ℕ)
      (Ψ : FinTensorProdSpace (𝕜 := ℝ) (fun _ : Fin d ↦ Ω) (fun _ : Fin d ↦ H)),
      (⇑Ψ : (Fin d → Ω) → ℝ) =ᵐ[Measure.pi fun _ : Fin d ↦ μ] 0 → Ψ = 0 by
    exact (subsetEquivFinTensorProd u).map_eq_zero_iff.mp (hfin_inj u.card _ hΨ_ae)
  intro d
  induction d with
  | zero =>
    intro Ψ hΨ
    have hex : ∃ p : Fin 0 → Ω, Ψ p = 0 := by
      by_contra hno
      push Not at hno
      have huniv : ({p : Fin 0 → Ω | Ψ p ≠ 0} : Set (Fin 0 → Ω)) = Set.univ :=
        Set.eq_univ_of_forall hno
      rw [Filter.EventuallyEq, ae_iff] at hΨ
      simp only [Pi.zero_apply, huniv, measure_univ] at hΨ
      exact one_ne_zero hΨ
    obtain ⟨p, hp⟩ := hex
    refine RKHS.ext fun q ↦ ?_
    have hqp : q = p := Subsingleton.elim q p
    rw [hqp, hp, RKHS.coe_zero, Pi.zero_apply]
  | succ d ih =>
    intro Ψ hΨ
    let mp := measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ μ) 0
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ Ω) 0
    let F := finTensorSuccEquivLocal (Ω := Ω) (H := H) d Ψ
    have hF_apply : ∀ (t : Ω) (x' : Fin d → Ω), F (t, x') = Ψ (e.symm (t, x')) := by
      intro t x'
      have hsymm : (finTensorSuccEquivLocal (Ω := Ω) (H := H) d).symm F = Ψ :=
        LinearIsometryEquiv.symm_apply_apply _ Ψ
      have heq : (finHeadTailEquiv (fun _ : Fin (d + 1) ↦ Ω)) (e.symm (t, x')) = (t, x') :=
        Prod.ext rfl rfl
      have hpb :
          ((pullbackSpaceEquivOfEquiv
            (H := TensorProdSpace H (FinTensorProdSpace (𝕜 := ℝ) (fun _ : Fin d ↦ Ω)
              (fun _ : Fin d ↦ H)))
            (finHeadTailEquiv (fun _ : Fin (d + 1) ↦ Ω))).symm F) (e.symm (t, x')) =
            F ((finHeadTailEquiv (fun _ : Fin (d + 1) ↦ Ω)) (e.symm (t, x'))) :=
        pullbackSpaceEquivOfEquiv_symm_apply
          (finHeadTailEquiv (fun _ : Fin (d + 1) ↦ Ω)) F (e.symm (t, x'))
      rw [← hsymm, finTensorSuccEquivLocal]
      exact (hpb.trans (congrArg F heq)).symm
    have hprod_ae : ∀ᵐ p : Ω × (Fin d → Ω) ∂(μ.prod (Measure.pi fun _ : Fin d ↦ μ)), F p = 0 := by
      filter_upwards [mp.symm.quasiMeasurePreserving.ae hΨ] with p hp
      rw [hF_apply p.1 p.2]
      exact hp
    have hcurry : ∀ᵐ t ∂μ, ∀ᵐ x' ∂(Measure.pi fun _ : Fin d ↦ μ), F (t, x') = 0 :=
      Measure.ae_ae_of_ae_prod hprod_ae
    have hslice_right_zero : ∀ᵐ t ∂μ, tensorSliceRight F t = 0 := by
      filter_upwards [hcurry] with t ht
      refine ih (tensorSliceRight F t) ?_
      filter_upwards [ht] with x' hx'
      rw [tensorSliceRight_apply, hx']
      rfl
    have hslice_left_zero : ∀ x' : Fin d → Ω, tensorSliceLeft F x' = 0 := by
      intro x'
      refine (injective_iff_map_eq_zero _).mp hS_inj (tensorSliceLeft F x') ?_
      refine Lp.ext ?_
      filter_upwards [coeFn_rkhsToL2CLM hL2 (tensorSliceLeft F x'),
        Lp.coeFn_zero ℝ 2 μ, hslice_right_zero] with t ht1 ht2 ht3
      rw [ht1, ht2, Pi.zero_apply, tensorSliceLeft_apply, ← tensorSliceRight_apply, ht3,
        RKHS.coe_zero, Pi.zero_apply]
    apply (finTensorSuccEquivLocal (Ω := Ω) (H := H) d).injective
    rw [map_zero]
    refine RKHS.ext fun ⟨t, x'⟩ ↦ ?_
    rw [RKHS.coe_zero, Pi.zero_apply, ← tensorSliceLeft_apply, hslice_left_zero x',
      RKHS.coe_zero, Pi.zero_apply]

end SubsetEmbedding

end Papers.arxiv_2206_07432

end
