module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonella Falini, Tadej Kanduc, Maria Lucia
   Sampoli, Alessandra Sestini, "IgA-BEM for 3D Helmholtz problems on multi-patch domains using
   B-spline tailored numerical integration", arXiv:2204.03940 (v1),
   https://arxiv.org/abs/2204.03940. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03940.MultiPatchGeometry

import PaperLib.Topology.Maps.ClosedCover
import TauCeti.Topology.Separation.InvFunOn

/-!
# Multi-Patch Isogeometric Spline Spaces, Collocation System, and Conformal Scaling

This module formalizes the discontinuous and $C^0$ inter-patch spline approximation spaces,
multi-patch collocation linear system and physical-to-parametric pullback identities, and conformal
patch-scaling identities for 3D Helmholtz IgA-BEM under standard Lean axioms:

1. **Discontinuous spline space, collocation system, and conformal scaling**: pushed-forward patch
   basis functions `patchBasisFun`, global degree-of-freedom dimension `multiPatchDOF`, Dirichlet
   and Neumann collocation linear system left-hand sides (`singleLayerOp_discontinuousApprox`,
   `neumannOp_discontinuousApprox`), matrix and right-hand-side parametric integral pullbacks, and
   exact conformal scaling invariance of `normalCross`, `surfaceAreaElement`, `unitNormal`, and the
   scaled Dirichlet collocation integrals.
2. **$C^0$ inter-patch continuous spline space**: `patchwiseSplineSpace`, `c0MultiPatchSpace`,
   interface-compatible glued functions `gluedPatchFun`, global continuity via closed-cover pasting
   over compact patches, edge/vertex and interior basis membership, almost-everywhere open-patch
   sum equivalence, and a curved 3D two-patch edge-glued B-spline basis instantiation.

## Main declarations

* `Papers.arxiv_2204_03940.patchBasisFun`, `Papers.arxiv_2204_03940.discontinuousApprox`,
  `Papers.arxiv_2204_03940.discontinuousSpace`, `Papers.arxiv_2204_03940.multiPatchDOF`,
  `Papers.arxiv_2204_03940.finrank_discontinuousSpace_eq_multiPatchDOF`
* `Papers.arxiv_2204_03940.singleLayerOp_discontinuousApprox`,
  `Papers.arxiv_2204_03940.neumannOp_discontinuousApprox`,
  `Papers.arxiv_2204_03940.dirichletMatrixEntry_eq_paramIntegral`,
  `Papers.arxiv_2204_03940.neumannMatrixEntry_eq_paramIntegral`,
  `Papers.arxiv_2204_03940.dirichletRHS_eq_paramSum`,
  `Papers.arxiv_2204_03940.neumannRHS_eq_paramSum`,
  `Papers.arxiv_2204_03940.dirichletMatrixEntry_conformal_scale`,
  `Papers.arxiv_2204_03940.dirichletRHS_conformal_scale`
* `Papers.arxiv_2204_03940.patchwiseSplineSpace`, `Papers.arxiv_2204_03940.c0MultiPatchSpace`,
  `Papers.arxiv_2204_03940.gluedPatchFun`,
  `Papers.arxiv_2204_03940.edgeBasis_mem_c0MultiPatchSpace`,
  `Papers.arxiv_2204_03940.interiorBasis_mem_c0MultiPatchSpace`,
  `Papers.arxiv_2204_03940.curvedArchEdgeBasis_mem_c0MultiPatchSpace`

## Source correspondence

`Main_rev_all.tex` (`arXiv:2204.03940v1`), Section 3
(, lines 310–398):
* Subsection 3.1 Discontinuous basis and collocation linear system (,
  –, lines 310–370): `patchBasisFun`, `discontinuousApprox`,
  `discontinuousSpace`, `multiPatchDOF`, `finrank_discontinuousSpace_eq_multiPatchDOF`,
  `dirichletMatrixEntry_eq_paramIntegral`, `neumannMatrixEntry_eq_paramIntegral`,
  `singleLayerOp_discontinuousApprox`, `neumannOp_discontinuousApprox`,
  `dirichletRHS_eq_paramSum`, `neumannRHS_eq_paramSum`.
* Conformal patch scaling (, , lines 371–382):
  `normalCross_inv_smul`, `surfaceAreaElement_inv_smul`, `unitNormal_inv_smul`,
  `dirichletMatrixEntry_conformal_scale`, `dirichletRHS_conformal_scale`.
* Subsection 3.2 $C^0$ continuous basis (lines 384–397): `patchwiseSplineSpace`,
  `c0MultiPatchSpace`, `gluedPatchFun`, `interiorBasis_mem_c0MultiPatchSpace`,
  `edgeBasis_mem_c0MultiPatchSpace`, `gluedPatchFun_ae_eq_sum_openPatch`,
  `singleLayerOp_gluedPatchFun_eq_paramSum`, `curvedArchEdgeBasis_mem_c0MultiPatchSpace`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2204_03940

open Filter Function InnerProductSpace MeasureTheory ParametricSurface Set WithLp
open scoped RealInnerProductSpace

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

noncomputable section

/-! ### 1. Discontinuous Basis, Collocation Matrix/RHS Pullbacks, and Conformal Scaling -/

/-- Pushed-forward patch basis function $B_{\mathbf{j}, \mathbf{d}}^{(\ell)}(\mathbf{x})$: equals
$\hat{B}(\mathbf{F}^{-1}(\mathbf{x}))$ for $\mathbf{x} \in \Gamma_{\mathrm{patch}}$ and $0$
outside $\Gamma_{\mathrm{patch}}$. -/
def patchBasisFun (F : ℝ² → ℝ³) (Γ_patch : Set ℝ³) (B_hat : ℝ² → ℝ) (x : ℝ³) : ℂ :=
  Γ_patch.indicator (fun y ↦ (B_hat (Function.invFunOn F unitSquare y) : ℂ)) x

theorem patchBasisFun_def (F : ℝ² → ℝ³) (Γ_patch : Set ℝ³) (B_hat : ℝ² → ℝ) :
    patchBasisFun F Γ_patch B_hat =
      Γ_patch.indicator fun y ↦ (B_hat (Function.invFunOn F unitSquare y) : ℂ) := by rfl

theorem patchBasisFun_of_mem {F : ℝ² → ℝ³} {Γ_patch : Set ℝ³} {B_hat : ℝ² → ℝ} {x : ℝ³}
    (hx : x ∈ Γ_patch) :
    patchBasisFun F Γ_patch B_hat x = (B_hat (Function.invFunOn F unitSquare x) : ℂ) :=
  Set.indicator_of_mem hx _

theorem patchBasisFun_of_notMem {F : ℝ² → ℝ³} {Γ_patch : Set ℝ³} {B_hat : ℝ² → ℝ} {x : ℝ³}
    (hx : x ∉ Γ_patch) : patchBasisFun F Γ_patch B_hat x = 0 := Set.indicator_of_notMem hx _

/-- Left-inverse identity `Function.invFunOn F unitSquare (F t) = t` on any regular patch. -/
theorem invFunOn_unitSquare_apply {F : ℝ² → ℝ³} (hF : IsRegularPatch F) {t : ℝ²}
    (ht : t ∈ unitSquare) : Function.invFunOn F unitSquare (F t) = t :=
  ((isRegularPatch_iff F).mp hF).2.2 (Function.invFunOn_apply_mem ht) ht
    (Function.invFunOn_apply_eq ht)

/-- Evaluating `patchBasisFun` at a mapped point $\mathbf{F}(\mathbf{t}) \in
\Gamma_{\mathrm{patch}}$ recovers $(\hat{B}(\mathbf{t}) : \mathbb{C})$. -/
theorem patchBasisFun_apply_image {F : ℝ² → ℝ³} {Γ_patch : Set ℝ³} {B_hat : ℝ² → ℝ} {t : ℝ²}
    (ht : t ∈ unitSquare) (hmem : F t ∈ Γ_patch) (hF : IsRegularPatch F) :
    patchBasisFun F Γ_patch B_hat (F t) = (B_hat t : ℂ) := by
  rw [patchBasisFun_of_mem hmem, invFunOn_unitSquare_apply hF ht]

/-- Patchwise linear combination $\phi_h(\mathbf{x}) = \sum_{\ell=1}^M \sum_{\mathbf{j} \in
\mathcal{J}^{(\ell)}} \alpha_{\mathbf{j}}^{(\ell)} B_{\mathbf{j},\mathbf{d}}^{(\ell)}(\mathbf{x})$
in the discontinuous multi-patch approximation space. -/
def discontinuousApprox {M : ℕ} {J : Fin M → Type*} [∀ ℓ, Fintype (J ℓ)]
    (F : Fin M → ℝ² → ℝ³) (Γ_patch : Fin M → Set ℝ³) (B_hat : ∀ ℓ, J ℓ → ℝ² → ℝ)
    (α : ∀ ℓ, J ℓ → ℂ) (x : ℝ³) : ℂ :=
  ∑ ℓ : Fin M, ∑ j : J ℓ, α ℓ j * patchBasisFun (F ℓ) (Γ_patch ℓ) (B_hat ℓ j) x

theorem discontinuousApprox_def {M : ℕ} {J : Fin M → Type*} [∀ ℓ, Fintype (J ℓ)]
    (F : Fin M → ℝ² → ℝ³) (Γ_patch : Fin M → Set ℝ³) (B_hat : ∀ ℓ, J ℓ → ℝ² → ℝ)
    (α : ∀ ℓ, J ℓ → ℂ) :
    discontinuousApprox F Γ_patch B_hat α =
      fun x ↦ ∑ ℓ : Fin M, ∑ j : J ℓ, α ℓ j * patchBasisFun (F ℓ) (Γ_patch ℓ) (B_hat ℓ j) x := by
  rfl

@[simp]
theorem discontinuousApprox_apply {M : ℕ} {J : Fin M → Type*} [∀ ℓ, Fintype (J ℓ)]
    (F : Fin M → ℝ² → ℝ³) (Γ_patch : Fin M → Set ℝ³) (B_hat : ∀ ℓ, J ℓ → ℝ² → ℝ)
    (α : ∀ ℓ, J ℓ → ℂ) (x : ℝ³) :
    discontinuousApprox F Γ_patch B_hat α x =
      ∑ ℓ : Fin M, ∑ j : J ℓ, α ℓ j * patchBasisFun (F ℓ) (Γ_patch ℓ) (B_hat ℓ j) x := by rfl

/-- Discontinuous multi-patch spline space $\mathcal{S}_{h, \mathbf{d}}$ spanned over $\mathbb{C}$
by all pushed-forward patch basis functions. -/
def discontinuousSpace {M : ℕ} {J : Fin M → Type*} (F : Fin M → ℝ² → ℝ³)
    (Γ_patch : Fin M → Set ℝ³) (B_hat : ∀ ℓ, J ℓ → ℝ² → ℝ) : Submodule ℂ (ℝ³ → ℂ) :=
  Submodule.span ℂ
    (Set.range fun p : (ℓ : Fin M) × J ℓ ↦ patchBasisFun (F p.1) (Γ_patch p.1) (B_hat p.1 p.2))

theorem discontinuousSpace_def {M : ℕ} {J : Fin M → Type*} (F : Fin M → ℝ² → ℝ³)
    (Γ_patch : Fin M → Set ℝ³) (B_hat : ∀ ℓ, J ℓ → ℝ² → ℝ) :
    discontinuousSpace F Γ_patch B_hat = Submodule.span ℂ
      (Set.range fun p : (ℓ : Fin M) × J ℓ ↦ patchBasisFun (F p.1) (Γ_patch p.1) (B_hat p.1 p.2)) :=
  by rfl

/-- Global degree-of-freedom count $N_{\mathrm{DOF}} = \sum_{\ell=1}^M |\mathcal{J}^{(\ell)}|$. -/
def multiPatchDOF (M : ℕ) (J : Fin M → Type*) [∀ ℓ, Fintype (J ℓ)] : ℕ :=
  ∑ ℓ : Fin M, Fintype.card (J ℓ)

theorem multiPatchDOF_def (M : ℕ) (J : Fin M → Type*) [∀ ℓ, Fintype (J ℓ)] :
    multiPatchDOF M J = ∑ ℓ : Fin M, Fintype.card (J ℓ) := by rfl

theorem card_sigma_eq_multiPatchDOF (M : ℕ) (J : Fin M → Type*) [∀ ℓ, Fintype (J ℓ)] :
    Fintype.card ((ℓ : Fin M) × J ℓ) = multiPatchDOF M J := Fintype.card_sigma

/-- When each patch's reference spline basis is $\mathbb{R}$-linearly independent on $(0, 1)^2$,
the global discontinuous multi-patch space over `S.openPatch` has complex dimension equal to
`multiPatchDOF M J`. -/
theorem finrank_discontinuousSpace_eq_multiPatchDOF {M : ℕ} (S : MultiPatchSurface M)
    {J : Fin M → Type*} [∀ ℓ, Fintype (J ℓ)] (B_hat : ∀ ℓ, J ℓ → ℝ² → ℝ)
    (hli : ∀ ℓ, LinearIndependent ℝ (fun j : J ℓ ↦ (interior unitSquare).domRestrict (B_hat ℓ j))) :
    Module.finrank ℂ (discontinuousSpace S.patch S.openPatch B_hat) = multiPatchDOF M J := by
  have hliC : LinearIndependent ℂ (fun p : (ℓ : Fin M) × J ℓ ↦
      patchBasisFun (S.patch p.1) (S.openPatch p.1) (B_hat p.1 p.2)) := by
    rw [Fintype.linearIndependent_iff]; intro c hc ⟨ℓ₀, j₀⟩
    have hpt (t : ℝ²) (ht : t ∈ interior unitSquare) :
        ∑ j : J ℓ₀, c ⟨ℓ₀, j⟩ * (B_hat ℓ₀ j t : ℂ) = 0 := by
      have hmem : S.patch ℓ₀ t ∈ S.openPatch ℓ₀ := S.openPatch_def ℓ₀ ▸ mem_image_of_mem _ ht
      have heval := congrFun hc (S.patch ℓ₀ t)
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
        Fintype.sum_sigma] at heval
      rw [Finset.sum_eq_single ℓ₀] at heval
      · rw [← heval]; exact Finset.sum_congr rfl fun j _ ↦ by
          rw [patchBasisFun_apply_image (interior_subset ht) hmem (S.regular ℓ₀)]
      · exact fun k _ hk ↦ Finset.sum_eq_zero fun j _ ↦ by
          simp [patchBasisFun_of_notMem
            (Set.disjoint_left.mp (S.pairwise_disjoint_openPatch hk.symm) hmem)]
      · simp
    have hre : ∑ j : J ℓ₀, (c ⟨ℓ₀, j⟩).re • (interior unitSquare).domRestrict (B_hat ℓ₀ j) = 0 := by
      ext ⟨t, ht⟩; simpa [Set.domRestrict] using congrArg Complex.re (hpt t ht)
    have him : ∑ j : J ℓ₀, (c ⟨ℓ₀, j⟩).im • (interior unitSquare).domRestrict (B_hat ℓ₀ j) = 0 := by
      ext ⟨t, ht⟩; simpa [Set.domRestrict] using congrArg Complex.im (hpt t ht)
    exact Complex.ext (Fintype.linearIndependent_iff.mp (hli ℓ₀) _ hre j₀)
      (Fintype.linearIndependent_iff.mp (hli ℓ₀) _ him j₀)
  rw [discontinuousSpace_def, finrank_span_eq_card hliC, card_sigma_eq_multiPatchDOF]

/-- Physical-to-parametric pullback identity for Dirichlet collocation matrix entries. -/
theorem dirichletMatrixEntry_eq_paramIntegral {F : ℝ² → ℝ³} (hF : IsRegularPatch F)
    (κ : ℝ) (x_i : ℝ³) (B_hat : ℝ² → ℝ) :
    ∫ y in F '' unitSquare,
        helmholtzGreen κ x_i y * patchBasisFun F (F '' unitSquare) B_hat y ∂μHE[2] =
      ∫ t in unitSquare,
        helmholtzGreen κ x_i (F t) * (B_hat t : ℂ) * (surfaceAreaElement F t : ℂ) := by
  rw [integral_image_eq_integral_surfaceAreaElement measurableSet_unitSquare
    (differentiableAt_of_isRegularPatch hF) (surfaceAreaElement_ne_zero_of_isRegularPatch hF)
    ((isRegularPatch_iff F).mp hF).2.2]
  refine setIntegral_congr_fun measurableSet_unitSquare fun t ht ↦ ?_
  rw [patchBasisFun_apply_image ht (mem_image_of_mem F ht) hF, Complex.real_smul, mul_comm]

/-- Physical-to-parametric pullback identity for Neumann collocation matrix entries. -/
theorem neumannMatrixEntry_eq_paramIntegral {F : ℝ² → ℝ³} (hF : IsRegularPatch F)
    (κ : ℝ) (x_i : ℝ³) (n : ℝ³ → ℝ³) (B_hat : ℝ² → ℝ) :
    (∫ y in F '' unitSquare,
        helmholtzNormalGreen κ x_i y (n y) * patchBasisFun F (F '' unitSquare) B_hat y ∂μHE[2]) +
      (1 / 2 : ℂ) * patchBasisFun F (F '' unitSquare) B_hat x_i =
    (∫ t in unitSquare, helmholtzNormalGreen κ x_i (F t) (n (F t)) * (B_hat t : ℂ) *
        (surfaceAreaElement F t : ℂ)) +
      (1 / 2 : ℂ) * patchBasisFun F (F '' unitSquare) B_hat x_i := by
  congr 1
  rw [integral_image_eq_integral_surfaceAreaElement measurableSet_unitSquare
    (differentiableAt_of_isRegularPatch hF) (surfaceAreaElement_ne_zero_of_isRegularPatch hF)
    ((isRegularPatch_iff F).mp hF).2.2]
  refine setIntegral_congr_fun measurableSet_unitSquare fun t ht ↦ ?_
  rw [patchBasisFun_apply_image ht (mem_image_of_mem F ht) hF, Complex.real_smul, mul_comm]

private theorem aeDisjoint_patch_unitSquare {M : ℕ} (S : MultiPatchSurface M) :
    Pairwise (AEDisjoint (μHE[2] : Measure ℝ³) on fun k ↦ S.patch k '' unitSquare) :=
  fun _ _ hne ↦ by simpa only [Function.onFun, S.closedPatch_def] using S.aeDisjoint_closedPatch hne

private theorem integral_carrier_eq_sum_paramIntegral {M : ℕ} (S : MultiPatchSurface M)
    (g : ℝ³ → ℂ) (hint : IntegrableOn g S.carrier μHE[2]) :
    ∫ y in S.carrier, g y ∂μHE[2] =
      ∑ k : Fin M, ∫ t in unitSquare, g (S.patch k t) * (surfaceAreaElement (S.patch k) t : ℂ) := by
  rw [S.carrier_eq_iUnion_patch] at hint ⊢
  have hcover : (⋃ j, S.patch j '' unitSquare) =ᵐ[μHE[2]] ⋃ j, S.patch j '' unitSquare :=
    EventuallyEqSet.rfl
  rw [integral_biUnion_eq_sum_integral_surfaceAreaElement_smul
    (fun _ ↦ measurableSet_unitSquare)
    (fun k ↦ differentiableAt_of_isRegularPatch (S.regular k))
    (fun k ↦ surfaceAreaElement_ne_zero_of_isRegularPatch (S.regular k))
    (fun k ↦ ((isRegularPatch_iff _).mp (S.regular k)).2.2)
    (aeDisjoint_patch_unitSquare S) hcover hint]
  refine Finset.sum_congr rfl fun k _ ↦ setIntegral_congr_fun measurableSet_unitSquare fun t _ ↦ ?_
  rw [Complex.real_smul, mul_comm]

private theorem integral_carrier_mul_openPatchBasisFun {M : ℕ} (S : MultiPatchSurface M)
    (K : ℝ³ → ℂ) (k : Fin M) (b : ℝ² → ℝ)
    (hint : IntegrableOn (fun y ↦ K y * patchBasisFun (S.patch k) (S.openPatch k) b y)
      S.carrier μHE[2]) :
    ∫ y in S.carrier, K y * patchBasisFun (S.patch k) (S.openPatch k) b y ∂μHE[2] =
      ∫ t in unitSquare,
        K (S.patch k t) * (b t : ℂ) * (surfaceAreaElement (S.patch k) t : ℂ) := by
  rw [integral_carrier_eq_sum_paramIntegral S _ hint, Finset.sum_eq_single k]
  · refine integral_congr_ae ((ae_restrict_iff' measurableSet_unitSquare).mpr ?_)
    filter_upwards [compl_mem_ae_iff.mpr volume_frontier_unitSquare] with t htnot ht
    have ht_int : t ∈ interior unitSquare := by
      by_contra hni; exact htnot ⟨isClosed_unitSquare.closure_eq.symm ▸ ht, hni⟩
    rw [patchBasisFun_apply_image ht (S.openPatch_def k ▸ mem_image_of_mem _ ht_int) (S.regular k)]
  · intro m _ hmk
    have hzero : EqOn (fun t ↦ (K (S.patch m t) *
        patchBasisFun (S.patch k) (S.openPatch k) b (S.patch m t)) *
        (surfaceAreaElement (S.patch m) t : ℂ)) 0 unitSquare := fun t ht ↦ by
      have hnot : S.patch m t ∉ S.openPatch k := fun hmem ↦
        Set.disjoint_left.mp (S.disjoint_interior_closed hmk.symm)
          (S.openPatch_def k ▸ hmem) (mem_image_of_mem _ ht)
      simp [patchBasisFun_of_notMem hnot]
    simp [setIntegral_congr_fun measurableSet_unitSquare hzero]
  · simp

private theorem integral_carrier_mul_discontinuousApprox {M : ℕ} (S : MultiPatchSurface M)
    {J : Fin M → Type*} [∀ ℓ, Fintype (J ℓ)] (B_hat : ∀ ℓ, J ℓ → ℝ² → ℝ)
    (α : ∀ ℓ, J ℓ → ℂ) (K : ℝ³ → ℂ)
    (hint : ∀ k j, IntegrableOn
      (fun y ↦ K y * patchBasisFun (S.patch k) (S.openPatch k) (B_hat k j) y) S.carrier μHE[2]) :
    ∫ y in S.carrier, K y * discontinuousApprox S.patch S.openPatch B_hat α y ∂μHE[2] =
      ∑ k : Fin M, ∑ j : J k, (∫ t in unitSquare,
        K (S.patch k t) * (B_hat k j t : ℂ) * (surfaceAreaElement (S.patch k) t : ℂ)) * α k j := by
  have hexp (y : ℝ³) : K y * discontinuousApprox S.patch S.openPatch B_hat α y =
      ∑ p : (k : Fin M) × J k,
        α p.1 p.2 * (K y * patchBasisFun (S.patch p.1) (S.openPatch p.1) (B_hat p.1 p.2) y) := by
    rw [discontinuousApprox_apply, Finset.mul_sum, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hexp]
  rw [integral_finsetSum _ fun p _ ↦ (hint p.1 p.2).const_mul (α p.1 p.2), Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, integral_carrier_mul_openPatchBasisFun S K k (B_hat k j) (hint k j),
    mul_comm]

/-- Multi-patch Dirichlet collocation linear system left-hand side: evaluating `singleLayerOp` on
`discontinuousApprox` at any collocation point $\mathbf{x}_i$ yields the block matrix-vector
expansion $\sum_{k=1}^M \sum_{j \in \mathcal{J}^{(k)}} A^{(\ell, k)}_{i, j} \alpha^{(k)}_j$. -/
theorem singleLayerOp_discontinuousApprox {M : ℕ} (S : MultiPatchSurface M)
    {J : Fin M → Type*} [∀ ℓ, Fintype (J ℓ)] (B_hat : ∀ ℓ, J ℓ → ℝ² → ℝ)
    (α : ∀ ℓ, J ℓ → ℂ) (κ : ℝ) (x_i : ℝ³)
    (hint : ∀ k j, IntegrableOn
      (fun y ↦ helmholtzGreen κ x_i y * patchBasisFun (S.patch k) (S.openPatch k) (B_hat k j) y)
      S.carrier μHE[2]) :
    singleLayerOp κ S.carrier (discontinuousApprox S.patch S.openPatch B_hat α) x_i =
      ∑ k : Fin M, ∑ j : J k, (∫ t in unitSquare, helmholtzGreen κ x_i (S.patch k t) *
        (B_hat k j t : ℂ) * (surfaceAreaElement (S.patch k) t : ℂ)) * α k j := by
  rw [singleLayerOp_apply]
  exact integral_carrier_mul_discontinuousApprox S B_hat α (helmholtzGreen κ x_i) hint

/-- Multi-patch Neumann collocation linear system left-hand side: evaluating
$\frac{1}{2}\phi_h + K_\kappa \phi_h$ on `discontinuousApprox` at any collocation point
$\mathbf{x}_i$ yields the block matrix-vector expansion
$\sum_{k=1}^M \sum_{j \in \mathcal{J}^{(k)}} A^{(\ell, k)}_{i, j} \alpha^{(k)}_j$. -/
theorem neumannOp_discontinuousApprox {M : ℕ} (S : MultiPatchSurface M)
    {J : Fin M → Type*} [∀ ℓ, Fintype (J ℓ)] (B_hat : ∀ ℓ, J ℓ → ℝ² → ℝ)
    (α : ∀ ℓ, J ℓ → ℂ) (κ : ℝ) (n : ℝ³ → ℝ³) (x_i : ℝ³)
    (hint : ∀ k j, IntegrableOn (fun y ↦ helmholtzNormalGreen κ x_i y (n y) *
      patchBasisFun (S.patch k) (S.openPatch k) (B_hat k j) y) S.carrier μHE[2]) :
    (1 / 2 : ℂ) * discontinuousApprox S.patch S.openPatch B_hat α x_i +
        doubleLayerOp κ S.carrier n (discontinuousApprox S.patch S.openPatch B_hat α) x_i =
      ∑ k : Fin M, ∑ j : J k, ((∫ t in unitSquare,
          helmholtzNormalGreen κ x_i (S.patch k t) (n (S.patch k t)) * (B_hat k j t : ℂ) *
            (surfaceAreaElement (S.patch k) t : ℂ)) +
          (1 / 2 : ℂ) * patchBasisFun (S.patch k) (S.openPatch k) (B_hat k j) x_i) * α k j := by
  rw [doubleLayerOp_apply,
    integral_carrier_mul_discontinuousApprox S B_hat α
      (fun y ↦ helmholtzNormalGreen κ x_i y (n y)) hint,
    discontinuousApprox_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Multi-patch Dirichlet collocation right-hand-side decomposition into parametric integrals over
$[0, 1]^2$. -/
theorem dirichletRHS_eq_paramSum {M : ℕ} (S : MultiPatchSurface M) (κ : ℝ) (x_i : ℝ³)
    (n : ℝ³ → ℝ³) (uD : ℝ³ → ℂ)
    (hint : IntegrableOn (fun y ↦ helmholtzNormalGreen κ x_i y (n y) * uD y) S.carrier μHE[2]) :
    doubleLayerOp κ S.carrier n uD x_i + (1 / 2 : ℂ) * uD x_i =
      (∑ k : Fin M, ∫ t in unitSquare, helmholtzNormalGreen κ x_i (S.patch k t) (n (S.patch k t)) *
        uD (S.patch k t) * (surfaceAreaElement (S.patch k) t : ℂ)) + (1 / 2 : ℂ) * uD x_i := by
  rw [doubleLayerOp_apply, integral_carrier_eq_sum_paramIntegral S _ hint]

/-- Multi-patch Neumann collocation right-hand-side decomposition into parametric integrals over
$[0, 1]^2$. -/
theorem neumannRHS_eq_paramSum {M : ℕ} (S : MultiPatchSurface M) (κ : ℝ) (x_i : ℝ³) (uN : ℝ³ → ℂ)
    (hint : IntegrableOn (fun y ↦ helmholtzGreen κ x_i y * uN y) S.carrier μHE[2]) :
    singleLayerOp κ S.carrier uN x_i =
      ∑ k : Fin M, ∫ t in unitSquare, helmholtzGreen κ x_i (S.patch k t) * uN (S.patch k t) *
        (surfaceAreaElement (S.patch k) t : ℂ) := by
  rw [singleLayerOp_apply, integral_carrier_eq_sum_paramIntegral S _ hint]

/-- Quadratic scaling of `normalCross` under uniform conformal patch scaling $\tilde{\mathbf{F}} =
\mu_k^{-1} \mathbf{F}$. -/
theorem normalCross_inv_smul (μ_k : ℝ) (F : ℝ² → ℝ³) (t : ℝ²) :
    normalCross (fun s ↦ μ_k⁻¹ • F s) t = (μ_k ^ 2)⁻¹ • normalCross F t := by
  have ht (i : Fin 2) : paramTangent (fun s ↦ μ_k⁻¹ • F s) t i = μ_k⁻¹ • paramTangent F t i := by
    change fderiv ℝ (μ_k⁻¹ • F) t (EuclideanSpace.single i 1) = μ_k⁻¹ • paramTangent F t i
    simp [fderiv_const_smul_field, paramTangent_def]
  rw [normalCross_def, normalCross_def, ht 0, ht 1]
  ext m; fin_cases m <;> · simp [cross_apply, sq]; ring

/-- Quadratic scaling of `surfaceAreaElement` under $\tilde{\mathbf{F}} = \mu_k^{-1} \mathbf{F}$
for $\mu_k > 0$. -/
theorem surfaceAreaElement_inv_smul {μ_k : ℝ} (hμ : 0 < μ_k) (F : ℝ² → ℝ³) (t : ℝ²) :
    surfaceAreaElement (fun s ↦ μ_k⁻¹ • F s) t = (μ_k ^ 2)⁻¹ * surfaceAreaElement F t := by
  rw [surfaceAreaElement_def, normalCross_inv_smul, norm_smul, Real.norm_of_nonneg (by positivity),
    surfaceAreaElement_def]

/-- Scale invariance of `unitNormal` under conformal patch scaling $\tilde{\mathbf{F}} =
\mu_k^{-1} \mathbf{F}$ for $\mu_k > 0$. -/
theorem unitNormal_inv_smul {μ_k : ℝ} (hμ : 0 < μ_k) (F : ℝ² → ℝ³) (t : ℝ²) :
    unitNormal (fun s ↦ μ_k⁻¹ • F s) t = unitNormal F t := by
  rw [unitNormal_def, unitNormal_def, normalCross_inv_smul, norm_smul,
    Real.norm_of_nonneg (by positivity), smul_smul, mul_inv, mul_right_comm,
    inv_mul_cancel₀ (inv_ne_zero (pow_ne_zero 2 hμ.ne')), one_mul]

/-- Conformal scaling $\tilde{\mathbf{F}} = \mu_k^{-1} \mathbf{F}$ preserves `IsRegularPatch` for
$\mu_k > 0$. -/
theorem isRegularPatch_inv_smul {μ_k : ℝ} (hμ : 0 < μ_k) {F : ℝ² → ℝ³} (hF : IsRegularPatch F) :
    IsRegularPatch (fun s ↦ μ_k⁻¹ • F s) := by
  rw [isRegularPatch_iff] at hF ⊢
  refine ⟨fun p hp ↦ (hF.1 p hp).const_smul μ_k⁻¹, fun p hp ↦ ?_,
    fun p hp q hq heq ↦ hF.2.2 hp hq ((smul_right_inj (inv_ne_zero hμ.ne')).mp heq)⟩
  rw [normalCross_inv_smul]
  exact smul_ne_zero (inv_ne_zero (pow_ne_zero 2 hμ.ne')) (hF.2.1 p hp)

/-- Conformal scaling identity for `helmholtzGreen` at scaled wavenumber $\kappa_k = \kappa \mu_k$
and scaled coordinates $\mu_k^{-1} \mathbf{x}, \mu_k^{-1} \mathbf{y}$. -/
theorem helmholtzGreen_conformal_scale {μ_k : ℝ} (hμ : 0 < μ_k) (κ : ℝ) (x y : ℝ³) :
    helmholtzGreen (κ * μ_k) (μ_k⁻¹ • x) (μ_k⁻¹ • y) = (μ_k : ℂ) * helmholtzGreen κ x y := by
  have hnorm : ‖μ_k⁻¹ • x - μ_k⁻¹ • y‖ = μ_k⁻¹ * ‖x - y‖ := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hμ.le)]
  have hμc : (μ_k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ.ne'
  rw [helmholtzGreen_def, helmholtzGreen_def, hnorm]; push_cast
  have hphase : Complex.I * ((κ : ℂ) * (μ_k : ℂ)) * ((μ_k : ℂ)⁻¹ * (‖x - y‖ : ℂ)) =
      Complex.I * (κ : ℂ) * (‖x - y‖ : ℂ) := by field_simp [hμc]
  rw [hphase]
  by_cases hr : (‖x - y‖ : ℂ) = 0
  · simp [hr]
  · field_simp [hμc, hr, Real.pi_ne_zero]

/-- Conformal scaling identity for `helmholtzNormalGreen` at scaled wavenumber $\kappa \mu_k$. -/
theorem helmholtzNormalGreen_conformal_scale {μ_k : ℝ} (hμ : 0 < μ_k) (κ : ℝ) (x y ny : ℝ³) :
    helmholtzNormalGreen (κ * μ_k) (μ_k⁻¹ • x) (μ_k⁻¹ • y) ny =
      (μ_k ^ 2 : ℂ) * helmholtzNormalGreen κ x y ny := by
  have hnorm : ‖μ_k⁻¹ • x - μ_k⁻¹ • y‖ = μ_k⁻¹ * ‖x - y‖ := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hμ.le)]
  have hinner : inner ℝ (μ_k⁻¹ • x - μ_k⁻¹ • y) ny = μ_k⁻¹ * inner ℝ (x - y) ny := by
    rw [← smul_sub, real_inner_smul_left]
  have hμc : (μ_k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ.ne'
  rw [helmholtzNormalGreen_def, helmholtzNormalGreen_def, helmholtzGreen_conformal_scale hμ,
    hnorm, hinner]
  by_cases hr : (‖x - y‖ : ℂ) = 0
  · simp [hr]
  · push_cast; field_simp [hμc, hr]

/-- Exact conformal patch-scaling invariance of Dirichlet collocation matrix parametric
integrals. -/
theorem dirichletMatrixEntry_conformal_scale {μ_k : ℝ} (hμ : 0 < μ_k) (κ : ℝ) (x : ℝ³)
    (F : ℝ² → ℝ³) (B_hat : ℝ² → ℝ) :
    (μ_k : ℂ) * ∫ t in unitSquare, helmholtzGreen (κ * μ_k) (μ_k⁻¹ • x) (μ_k⁻¹ • F t) *
        (B_hat t : ℂ) * (surfaceAreaElement (fun s ↦ μ_k⁻¹ • F s) t : ℂ) =
      ∫ t in unitSquare,
        helmholtzGreen κ x (F t) * (B_hat t : ℂ) * (surfaceAreaElement F t : ℂ) := by
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_unitSquare fun t _ ↦ ?_
  have hμc : (μ_k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ.ne'
  rw [helmholtzGreen_conformal_scale hμ, surfaceAreaElement_inv_smul hμ]
  push_cast; field_simp [hμc]

/-- Exact conformal patch-scaling invariance of Dirichlet right-hand-side parametric integrals. -/
theorem dirichletRHS_conformal_scale {μ_k : ℝ} (hμ : 0 < μ_k) (κ : ℝ) (x : ℝ³)
    (F : ℝ² → ℝ³) (uD : ℝ³ → ℂ) :
    ∫ t in unitSquare, helmholtzNormalGreen (κ * μ_k) (μ_k⁻¹ • x) (μ_k⁻¹ • F t)
        (unitNormal (fun s ↦ μ_k⁻¹ • F s) t) * uD (F t) *
        (surfaceAreaElement (fun s ↦ μ_k⁻¹ • F s) t : ℂ) =
      ∫ t in unitSquare, helmholtzNormalGreen κ x (F t) (unitNormal F t) * uD (F t) *
        (surfaceAreaElement F t : ℂ) := by
  refine setIntegral_congr_fun measurableSet_unitSquare fun t _ ↦ ?_
  have hμc : (μ_k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ.ne'
  rw [unitNormal_inv_smul hμ, helmholtzNormalGreen_conformal_scale hμ,
    surfaceAreaElement_inv_smul hμ]
  push_cast; field_simp [hμc]

/-! ### 2. $C^0$ Inter-Patch Continuous Spline Space and Glued Basis Functions -/

/-- Space of functions on $\mathbb{R}^3$ whose restriction to every closed patch
$\overline{\Gamma}^{(\ell)}$ is the pushforward along $\mathbf{F}^{(\ell)}$ of a function in the
complex span of the reference spline basis $\hat{B}^{(\ell)}$. -/
def patchwiseSplineSpace {M : ℕ} (S : MultiPatchSurface M) {J : Fin M → Type*}
    (B_hat : ∀ ℓ, J ℓ → ℝ² → ℝ) : Submodule ℂ (ℝ³ → ℂ) where
  carrier := {φ | ∀ ℓ : Fin M,
    ∃ ψ ∈ Submodule.span ℂ (Set.range fun j : J ℓ ↦ fun t : ℝ² ↦ (B_hat ℓ j t : ℂ)),
      EqOn φ (fun x ↦ ψ (Function.invFunOn (S.patch ℓ) unitSquare x)) (S.closedPatch ℓ)}
  zero_mem' _ := ⟨0, Submodule.zero_mem _, fun _ _ ↦ rfl⟩
  add_mem' h₁ h₂ ℓ := by
    obtain ⟨ψ₁, hψ₁, heq₁⟩ := h₁ ℓ; obtain ⟨ψ₂, hψ₂, heq₂⟩ := h₂ ℓ
    exact ⟨ψ₁ + ψ₂, Submodule.add_mem _ hψ₁ hψ₂, fun x hx ↦ by simp [heq₁ hx, heq₂ hx]⟩
  smul_mem' c {_} h ℓ := by
    obtain ⟨ψ, hψ, heq⟩ := h ℓ
    exact ⟨c • ψ, Submodule.smul_mem _ c hψ, fun x hx ↦ by simp [heq hx]⟩

@[simp]
theorem mem_patchwiseSplineSpace_iff {M : ℕ} (S : MultiPatchSurface M) {J : Fin M → Type*}
    (B_hat : ∀ ℓ, J ℓ → ℝ² → ℝ) (φ : ℝ³ → ℂ) :
    φ ∈ patchwiseSplineSpace S B_hat ↔ ∀ ℓ : Fin M,
      ∃ ψ ∈ Submodule.span ℂ (Set.range fun j : J ℓ ↦ fun t : ℝ² ↦ (B_hat ℓ j t : ℂ)),
        EqOn φ (fun x ↦ ψ (Function.invFunOn (S.patch ℓ) unitSquare x)) (S.closedPatch ℓ) := by rfl

/-- $C^0$ inter-patch continuous spline space $\mathcal{S}^0_{h, \mathbf{d}} =
\mathcal{S}_{h, \mathbf{d}} \cap C^0(\Gamma)$ over a `MultiPatchSurface`. -/
def c0MultiPatchSpace {M : ℕ} (S : MultiPatchSurface M) {J : Fin M → Type*}
    (B_hat : ∀ ℓ, J ℓ → ℝ² → ℝ) : Submodule ℂ (ℝ³ → ℂ) where
  carrier := {φ | φ ∈ patchwiseSplineSpace S B_hat ∧ ContinuousOn φ S.carrier}
  zero_mem' := ⟨Submodule.zero_mem _, continuousOn_const⟩
  add_mem' h₁ h₂ := ⟨Submodule.add_mem _ h₁.1 h₂.1, h₁.2.add h₂.2⟩
  smul_mem' c {_} h := ⟨Submodule.smul_mem _ c h.1, h.2.const_smul c⟩

@[simp]
theorem mem_c0MultiPatchSpace_iff {M : ℕ} (S : MultiPatchSurface M) {J : Fin M → Type*}
    (B_hat : ∀ ℓ, J ℓ → ℝ² → ℝ) (φ : ℝ³ → ℂ) :
    φ ∈ c0MultiPatchSpace S B_hat ↔
      φ ∈ patchwiseSplineSpace S B_hat ∧ ContinuousOn φ S.carrier := by rfl

private theorem continuousOn_patch_unitSquare {M : ℕ} (S : MultiPatchSurface M) (ℓ : Fin M) :
    ContinuousOn (S.patch ℓ) unitSquare := fun ξ hξ ↦
  (differentiableAt_of_isRegularPatch (S.regular ℓ) ξ hξ).continuousAt.continuousWithinAt

private theorem isClosed_closedPatch {M : ℕ} (S : MultiPatchSurface M) (ℓ : Fin M) :
    IsClosed (S.closedPatch ℓ) := by
  rw [S.closedPatch_def]
  exact (isCompact_unitSquare.image_of_continuousOn (continuousOn_patch_unitSquare S ℓ)).isClosed

private theorem continuousOn_invFunOn_closedPatch {M : ℕ} (S : MultiPatchSurface M) (ℓ : Fin M) :
    ContinuousOn (Function.invFunOn (S.patch ℓ) unitSquare) (S.closedPatch ℓ) := by
  rw [S.closedPatch_def]
  exact (continuousOn_patch_unitSquare S ℓ).continuousOn_invFunOn_image_of_isCompact
    isCompact_unitSquare Subset.rfl ((isRegularPatch_iff _).mp (S.regular ℓ)).2.2 (by simp)

/-- Multi-patch function glued across $\Gamma = \bigcup_{\ell=1}^M \overline{\Gamma}^{(\ell)}$ from
patchwise reference functions `b_hat`. -/
def gluedPatchFun {M : ℕ} (S : MultiPatchSurface M) (b_hat : Fin M → ℝ² → ℝ) (x : ℝ³) : ℂ :=
  by classical exact if h : ∃ ℓ, x ∈ S.closedPatch ℓ then
    (b_hat h.choose (Function.invFunOn (S.patch h.choose) unitSquare x) : ℂ) else 0

theorem gluedPatchFun_of_notMem {M : ℕ} (S : MultiPatchSurface M) (b_hat : Fin M → ℝ² → ℝ)
    {x : ℝ³} (hx : ∀ ℓ, x ∉ S.closedPatch ℓ) : gluedPatchFun S b_hat x = 0 := by
  classical unfold gluedPatchFun; split_ifs with h
  · exact absurd h.choose_spec (hx h.choose)
  · rfl

/-- Under interface pullback agreement on $\overline{\Gamma}^{(\ell)} \cap \overline{\Gamma}^{(k)}$,
`gluedPatchFun` restricts to $\hat{b}^{(\ell)} \circ (\mathbf{F}^{(\ell)})^{-1}$ on every closed
patch $\overline{\Gamma}^{(\ell)}$ independently of patch selection. -/
theorem gluedPatchFun_apply_closedPatch {M : ℕ} (S : MultiPatchSurface M)
    {b_hat : Fin M → ℝ² → ℝ}
    (hcompat : ∀ ℓ k x, x ∈ S.closedPatch ℓ ∩ S.closedPatch k →
      b_hat ℓ (Function.invFunOn (S.patch ℓ) unitSquare x) =
        b_hat k (Function.invFunOn (S.patch k) unitSquare x))
    {ℓ : Fin M} {x : ℝ³} (hx : x ∈ S.closedPatch ℓ) :
    gluedPatchFun S b_hat x = (b_hat ℓ (Function.invFunOn (S.patch ℓ) unitSquare x) : ℂ) := by
  classical unfold gluedPatchFun; split_ifs with hex
  · exact congrArg Complex.ofReal (hcompat hex.choose ℓ x ⟨hex.choose_spec, hx⟩)
  · exact absurd ⟨ℓ, hx⟩ hex

/-- Pointwise evaluation of `gluedPatchFun` at $\mathbf{F}^{(\ell)}(\mathbf{t})$ for
$\mathbf{t} \in [0, 1]^2$. -/
theorem gluedPatchFun_apply_image {M : ℕ} (S : MultiPatchSurface M) {b_hat : Fin M → ℝ² → ℝ}
    (hcompat : ∀ ℓ k x, x ∈ S.closedPatch ℓ ∩ S.closedPatch k →
      b_hat ℓ (Function.invFunOn (S.patch ℓ) unitSquare x) =
        b_hat k (Function.invFunOn (S.patch k) unitSquare x))
    (ℓ : Fin M) {t : ℝ²} (ht : t ∈ unitSquare) :
    gluedPatchFun S b_hat (S.patch ℓ t) = (b_hat ℓ t : ℂ) := by
  rw [gluedPatchFun_apply_closedPatch S hcompat (S.closedPatch_def ℓ ▸ mem_image_of_mem _ ht),
    invFunOn_unitSquare_apply (S.regular ℓ) ht]

/-- Closed-cover pasting theorem for `gluedPatchFun`: continuous reference functions satisfying
interface pullback compatibility paste to a globally continuous function on $\Gamma$. -/
theorem continuousOn_gluedPatchFun {M : ℕ} (S : MultiPatchSurface M) {b_hat : Fin M → ℝ² → ℝ}
    (hcont : ∀ ℓ, ContinuousOn (b_hat ℓ) unitSquare)
    (hcompat : ∀ ℓ k x, x ∈ S.closedPatch ℓ ∩ S.closedPatch k →
      b_hat ℓ (Function.invFunOn (S.patch ℓ) unitSquare x) =
        b_hat k (Function.invFunOn (S.patch k) unitSquare x)) :
    ContinuousOn (gluedPatchFun S b_hat) S.carrier := by
  rw [MultiPatchSurface.carrier_def,
    PaperLib.LocallyFinite.continuousOn_iUnion_iff_of_isClosed
      (locallyFinite_of_finite _) (isClosed_closedPatch S)]
  intro ℓ
  refine (Complex.continuous_ofReal.comp_continuousOn
    ((hcont ℓ).comp (continuousOn_invFunOn_closedPatch S ℓ) ?_)).congr fun x hx ↦
      gluedPatchFun_apply_closedPatch S hcompat hx
  rw [S.closedPatch_def]; rintro x ⟨t, ht, rfl⟩; rwa [invFunOn_unitSquare_apply (S.regular ℓ) ht]

/-- **Edge and vertex glued basis theorem**: compatible continuous reference basis functions across
patches glue into an element of `c0MultiPatchSpace`. -/
theorem edgeBasis_mem_c0MultiPatchSpace {M : ℕ} (S : MultiPatchSurface M) {J : Fin M → Type*}
    (B_hat : ∀ ℓ, J ℓ → ℝ² → ℝ) (b_hat : Fin M → ℝ² → ℝ)
    (hspan : ∀ ℓ, (fun t : ℝ² ↦ (b_hat ℓ t : ℂ)) ∈
      Submodule.span ℂ (Set.range fun j : J ℓ ↦ fun t : ℝ² ↦ (B_hat ℓ j t : ℂ)))
    (hcont : ∀ ℓ, ContinuousOn (b_hat ℓ) unitSquare)
    (hcompat : ∀ ℓ k x, x ∈ S.closedPatch ℓ ∩ S.closedPatch k →
      b_hat ℓ (Function.invFunOn (S.patch ℓ) unitSquare x) =
        b_hat k (Function.invFunOn (S.patch k) unitSquare x)) :
    gluedPatchFun S b_hat ∈ c0MultiPatchSpace S B_hat := by
  rw [mem_c0MultiPatchSpace_iff, mem_patchwiseSplineSpace_iff]
  exact ⟨fun ℓ ↦ ⟨fun t ↦ (b_hat ℓ t : ℂ), hspan ℓ, fun x hx ↦
    gluedPatchFun_apply_closedPatch S hcompat hx⟩, continuousOn_gluedPatchFun S hcont hcompat⟩

/-- **Interior basis theorem**: any continuous reference basis function
$\hat{B}_{\mathbf{j}}^{(\ell)}$ vanishing on $\partial([0, 1]^2)$, extended by $0$ outside
$\overline{\Gamma}^{(\ell)}$, belongs to `c0MultiPatchSpace`. -/
theorem interiorBasis_mem_c0MultiPatchSpace {M : ℕ} (S : MultiPatchSurface M) {J : Fin M → Type*}
    (B_hat : ∀ ℓ, J ℓ → ℝ² → ℝ) (ℓ : Fin M) (j₀ : J ℓ)
    (hcont : ContinuousOn (B_hat ℓ j₀) unitSquare)
    (hfr : ∀ t ∈ frontier unitSquare, B_hat ℓ j₀ t = 0) :
    patchBasisFun (S.patch ℓ) (S.closedPatch ℓ) (B_hat ℓ j₀) ∈ c0MultiPatchSpace S B_hat := by
  let b_hat : Fin M → ℝ² → ℝ := fun k ↦ if k = ℓ then B_hat ℓ j₀ else 0
  have hcompat : ∀ m k x, x ∈ S.closedPatch m ∩ S.closedPatch k →
      b_hat m (Function.invFunOn (S.patch m) unitSquare x) =
        b_hat k (Function.invFunOn (S.patch k) unitSquare x) := by
    intro m k x hx
    by_cases hmk : m = k
    · subst hmk; rfl
    · have hsub := S.inter_closedPatch_subset_frontier hmk hx
      have hzero : ∀ p, x ∈ S.patch p '' frontier unitSquare →
          b_hat p (Function.invFunOn (S.patch p) unitSquare x) = 0 := by
        rintro p ⟨t, ht, rfl⟩
        rw [invFunOn_unitSquare_apply (S.regular p) (frontier_unitSquare_subset ht)]
        by_cases hp : p = ℓ <;> simp [b_hat, hp, hfr t ht]
      rw [hzero m hsub.1, hzero k hsub.2]
  have heq : patchBasisFun (S.patch ℓ) (S.closedPatch ℓ) (B_hat ℓ j₀) = gluedPatchFun S b_hat := by
    ext x; by_cases hx : ∃ m, x ∈ S.closedPatch m
    · obtain ⟨m, hm⟩ := hx; rw [gluedPatchFun_apply_closedPatch S hcompat hm]
      by_cases hxℓ : x ∈ S.closedPatch ℓ
      · rw [patchBasisFun_of_mem hxℓ, ← hcompat ℓ m x ⟨hxℓ, hm⟩]; simp [b_hat]
      · simp [patchBasisFun_of_notMem hxℓ, b_hat, show m ≠ ℓ from fun h ↦ hxℓ (h ▸ hm)]
    · push Not at hx; rw [patchBasisFun_of_notMem (hx ℓ), gluedPatchFun_of_notMem S b_hat hx]
  rw [heq]
  refine edgeBasis_mem_c0MultiPatchSpace S B_hat b_hat (fun k ↦ ?_) (fun k ↦ ?_) hcompat
  · by_cases hk : k = ℓ
    · subst hk; simp only [b_hat, ↓reduceIte]; exact Submodule.subset_span ⟨j₀, rfl⟩
    · simp only [b_hat, hk, ↓reduceIte, Pi.zero_apply, Complex.ofReal_zero]
      exact Submodule.zero_mem _
  · by_cases hk : k = ℓ
    · subst hk; simpa [b_hat] using hcont
    · simp only [b_hat, hk, ↓reduceIte]; exact continuousOn_const

/-- On $\Gamma$, `gluedPatchFun` agrees `μHE[2]`-almost everywhere with the discontinuous open-patch
basis sum $\sum_{\ell=1}^M B^{(\ell)}_{\mathrm{open}}$. -/
theorem gluedPatchFun_ae_eq_sum_openPatch {M : ℕ} (S : MultiPatchSurface M)
    {b_hat : Fin M → ℝ² → ℝ}
    (hcompat : ∀ ℓ k x, x ∈ S.closedPatch ℓ ∩ S.closedPatch k →
      b_hat ℓ (Function.invFunOn (S.patch ℓ) unitSquare x) =
        b_hat k (Function.invFunOn (S.patch k) unitSquare x)) :
    gluedPatchFun S b_hat =ᵐ[μHE[2].restrict S.carrier]
      fun x ↦ ∑ ℓ : Fin M, patchBasisFun (S.patch ℓ) (S.openPatch ℓ) (b_hat ℓ) x := by
  have hnull : μHE[2] (⋃ ℓ : Fin M, S.patch ℓ '' frontier unitSquare) = 0 :=
    measure_iUnion_null fun ℓ ↦ measure_image_frontier_unitSquare_eq_zero (S.regular ℓ)
  rw [EventuallyEq, MultiPatchSurface.carrier_def,
    ae_restrict_iff' (MeasurableSet.iUnion fun ℓ ↦ (isClosed_closedPatch S ℓ).measurableSet)]
  filter_upwards [compl_mem_ae_iff.mpr hnull] with x hxnot hxmem
  obtain ⟨ℓ₀, hmem₀⟩ := mem_iUnion.mp hxmem
  obtain ⟨t, ht, rfl⟩ := S.closedPatch_def ℓ₀ ▸ hmem₀
  have ht_int : t ∈ interior unitSquare := by
    by_contra hni
    exact hxnot (mem_iUnion.mpr
      ⟨ℓ₀, mem_image_of_mem _ ⟨isClosed_unitSquare.closure_eq.symm ▸ ht, hni⟩⟩)
  have hopen₀ : S.patch ℓ₀ t ∈ S.openPatch ℓ₀ := S.openPatch_def ℓ₀ ▸ mem_image_of_mem _ ht_int
  rw [gluedPatchFun_apply_image S hcompat ℓ₀ ht, Finset.sum_eq_single ℓ₀]
  · exact (patchBasisFun_apply_image ht hopen₀ (S.regular ℓ₀)).symm
  · exact fun k _ hk ↦ patchBasisFun_of_notMem
      (Set.disjoint_left.mp (S.pairwise_disjoint_openPatch hk.symm) hopen₀)
  · simp

/-- Single-layer collocation matrix integral of a $C^0$ glued basis function decomposes as the sum
of single-patch parametric integrals over $[0, 1]^2$. -/
theorem singleLayerOp_gluedPatchFun_eq_paramSum {M : ℕ} (S : MultiPatchSurface M)
    {b_hat : Fin M → ℝ² → ℝ}
    (hcompat : ∀ ℓ k x, x ∈ S.closedPatch ℓ ∩ S.closedPatch k →
      b_hat ℓ (Function.invFunOn (S.patch ℓ) unitSquare x) =
        b_hat k (Function.invFunOn (S.patch k) unitSquare x))
    (κ : ℝ) (x_i : ℝ³)
    (hint : IntegrableOn (fun y ↦ helmholtzGreen κ x_i y * gluedPatchFun S b_hat y)
      S.carrier μHE[2]) :
    singleLayerOp κ S.carrier (gluedPatchFun S b_hat) x_i =
      ∑ k : Fin M, ∫ t in unitSquare, helmholtzGreen κ x_i (S.patch k t) * (b_hat k t : ℂ) *
        (surfaceAreaElement (S.patch k) t : ℂ) := by
  rw [neumannRHS_eq_paramSum S κ x_i (gluedPatchFun S b_hat) hint]
  refine Finset.sum_congr rfl fun k _ ↦ setIntegral_congr_fun measurableSet_unitSquare fun t ht ↦ ?_
  rw [gluedPatchFun_apply_image S hcompat k ht]

/-- Non-vacuity of `c0MultiPatchSpace` on the curved 3D two-patch `curvedArchSurface`: the
bi-degree $(1, 2)$ clamped B-spline edge basis functions $u \cdot 2v(1-v)$ on patch $0$ and
$(1-u) \cdot 2v(1-v)$ on patch $1$ glue continuously across the shared crest with positive value
$1/2$ at $(0, 1/2, 1)$. -/
theorem curvedArchEdgeBasis_mem_c0MultiPatchSpace :
    let B_hat : Fin 2 → Fin 2 × Fin 3 → ℝ² → ℝ := fun _ j t ↦
      bivBSplineBasis (BSpline.clampedUniformKnot 1 1 0 1) (BSpline.clampedUniformKnot 2 2 0 1)
        1 2 1 2 j t
    let b_edge : Fin 2 → ℝ² → ℝ := ![B_hat 0 (1, 1), B_hat 1 (0, 1)]
    gluedPatchFun curvedArchSurface b_edge ∈ c0MultiPatchSpace curvedArchSurface B_hat ∧
      gluedPatchFun curvedArchSurface b_edge (toLp 2 ![0, 1 / 2, 1]) = (1 / 2 : ℂ) := by
  intro B_hat b_edge
  have heval0 (t : ℝ²) (ht : t ∈ unitSquare) : b_edge 0 t = t 0 * (2 * t 1 * (1 - t 1)) := by
    rw [mem_unitSquare_iff] at ht
    simp [b_edge, B_hat, (clampedBasis_lin_uniform_eval ht.1).2,
      (clampedBasis_quad_uniform_eval ht.2).2.1]
  have heval1 (t : ℝ²) (ht : t ∈ unitSquare) : b_edge 1 t = (1 - t 0) * (2 * t 1 * (1 - t 1)) := by
    rw [mem_unitSquare_iff] at ht
    simp [b_edge, B_hat, (clampedBasis_lin_uniform_eval ht.1).1,
      (clampedBasis_quad_uniform_eval ht.2).2.1]
  have hcompat : ∀ ℓ k x, x ∈ curvedArchSurface.closedPatch ℓ ∩ curvedArchSurface.closedPatch k →
      b_edge ℓ (Function.invFunOn (curvedArchSurface.patch ℓ) unitSquare x) =
        b_edge k (Function.invFunOn (curvedArchSurface.patch k) unitSquare x) := by
    have hedge : ∀ x ∈ curvedArchSurface.closedPatch 0 ∩ curvedArchSurface.closedPatch 1,
        b_edge 0 (Function.invFunOn (curvedArchSurface.patch 0) unitSquare x) =
          b_edge 1 (Function.invFunOn (curvedArchSurface.patch 1) unitSquare x) := by
      rintro x ⟨h0, h1⟩
      obtain ⟨p, hp, rfl⟩ := curvedArchSurface.closedPatch_def 0 ▸ h0
      obtain ⟨q, hq, hEq⟩ := curvedArchSurface.closedPatch_def 1 ▸ h1
      obtain ⟨hp1, hq0, hy⟩ := curvedArchSurface_eq_on_inter hp hq hEq.symm
      rw [invFunOn_unitSquare_apply (curvedArchSurface.regular 0) hp, hEq.symm,
        invFunOn_unitSquare_apply (curvedArchSurface.regular 1) hq, heval0 p hp, heval1 q hq,
        hp1, hq0, hy]; ring
    intro ℓ k x hx; fin_cases ℓ <;> fin_cases k
    · rfl
    · exact hedge x hx
    · exact (hedge x ⟨hx.2, hx.1⟩).symm
    · rfl
  refine ⟨edgeBasis_mem_c0MultiPatchSpace curvedArchSurface B_hat b_edge (fun ℓ ↦ ?_)
    (fun ℓ ↦ ?_) hcompat, ?_⟩
  · fin_cases ℓ <;> [exact Submodule.subset_span ⟨(1, 1), rfl⟩;
      exact Submodule.subset_span ⟨(0, 1), rfl⟩]
  · have hc0 : Continuous (fun t : ℝ² ↦ t 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) 0 : ℝ² →L[ℝ] ℝ).continuous
    have hc1 : Continuous (fun t : ℝ² ↦ t 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) 1 : ℝ² →L[ℝ] ℝ).continuous
    fin_cases ℓ
    · exact (hc0.mul ((continuous_const.mul hc1).mul
        (continuous_const.sub hc1))).continuousOn.congr heval0
    · exact ((continuous_const.sub hc0).mul ((continuous_const.mul hc1).mul
        (continuous_const.sub hc1))).continuousOn.congr heval1
  · have ht_mem : toLp 2 ![1, (1 / 2 : ℝ)] ∈ unitSquare := by
      rw [mem_unitSquare_iff]; simp; norm_num
    rw [← (curvedArchSurface_shared_edge (1 / 2)).1,
      gluedPatchFun_apply_image curvedArchSurface hcompat 0 ht_mem, heval0 _ ht_mem]
    simp; norm_num

end
end Papers.arxiv_2204_03940
