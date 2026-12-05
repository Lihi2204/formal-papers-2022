module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gordon W. Semenoff, "Boundary
   ferromagnetism in zigzag edged graphene", arXiv:2211.09282, https://arxiv.org/abs/2211.09282,
   DOI: https://doi.org/10.1063/5.0135165. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_09282.DegeneratePerturbation
public import Papers.arxiv_2211_09282.InteractionKernel
public import Papers.arxiv_2211_09282.ShiftSinglet

/-!
# First-Order Degenerate Perturbation Theory on the Dirac-Sea Edge Subspace

Exact first-order Rayleigh–Schrödinger degenerate perturbation reduction of the interacting
bipartite tight-binding Hamiltonian $H = H_0 + H_{\mathrm{int}}$ onto the Dirac-sea
$\gamma$-subspace (`gammaStateEmbed hT`), proving $\mathcal{H}_{\gamma\gamma'} =
\langle \gamma | h_{\mathrm{int}} | \gamma' \rangle + (E_0 + E^{(1)}) \langle \gamma | \gamma'
\rangle$ under standard Lean axioms for Gordon W. Semenoff, *Boundary ferromagnetism in zigzag
edged graphene*, *J. Math. Phys.* 64, 072301 (2023) (`arXiv:2211.09282v1`).

## Main declarations

* `edgeEdgeInteractionInner`, `edgeBulkInteractionInner`, `bulkBulkInteractionInner`,
  `fockInteractionHam_gamma_inner_eq_sum`: exact decomposition of $\langle \gamma | H_{\mathrm{int}}
  | \gamma' \rangle$ into edge–edge, edge–bulk, and bulk–bulk sectors.
* `edgeBulkInteractionInner_eq`, `bulkBulkInteractionInner_eq_proj`, `bulkBulkInteractionInner_eq`,
  `fockInteractionHam_gamma_inner`, `totalTightBindingHam_gamma_inner`: exact evaluation of
  edge–bulk and bulk–bulk sectors and total first-order
  effective matrix $\mathcal{H}_{\gamma\gamma'}$.
* `inner_projectedEdgeInteractionHam_self_re_nonneg`, `projectedEdgeInteractionHam_eq_zero_iff`,
  `suNSingletSubspace_le_ker_projectedEdgeInteractionHam`,
  `totalTightBindingHam_gamma_inner_eq_of_mem_suNSingletSubspace`,
  `zigzagRibbonTotalHam_gamma_inner`: positive semi-definiteness of $h_{\mathrm{int}}$, exact
  ground-state energy $E_0 + E^{(1)}$ on the half-filled $\mathfrak{su}(N)$-singlet multiplet,
  and specialization to the finite $L \times W$ zigzag-bearded cylinder.

## Source correspondence

* Section III (, , , , ,
  , , , lines 377–562): `edgeEdgeInteractionInner`,
  `edgeBulkInteractionInner`, `bulkBulkInteractionInner`, `fockInteractionHam_gamma_inner_eq_sum`,
  `edgeBulkInteractionInner_eq`, `bulkBulkInteractionInner_eq_proj`, `bulkBulkInteractionInner_eq`,
  `fockInteractionHam_gamma_inner`, `totalTightBindingHam_gamma_inner`,
  `inner_projectedEdgeInteractionHam_self_re_nonneg`, `projectedEdgeInteractionHam_eq_zero_iff`,
  `suNSingletSubspace_le_ker_projectedEdgeInteractionHam`,
  `totalTightBindingHam_gamma_inner_eq_of_mem_suNSingletSubspace`,
  `zigzagRibbonTotalHam_gamma_inner`.

## Formalization Notes

* `arXiv:2211.09282v1`, `edge_zigzag.tex` `(\ref{bb})` (lines 427–429): the bulk–bulk matrix
  element $\langle \gamma | H_{\mathrm{int}} | \gamma' \rangle_{\mathrm{bulk-bulk}}$ is written
  with an extraneous $+ E_0 \delta_{\gamma,\gamma'}$ term even though $E_0 \delta_{\gamma,\gamma'}$
  is the $H_0$ contribution already separated in `(\ref{curlyH})` and omitted in `(\ref{bb1})` and
  `(\ref{int3})`. At $V = 0$ on `zigzagRibbonHopping 5 1 1`, `fockInteractionHam 0` vanishes
  identically while `vacuumEnergyE0` is strictly negative
  (`fockInteractionHam_zero_gamma_inner_ne_vacuumEnergyE0`).
-/

public section

namespace Papers.arxiv_2211_09282

open scoped InnerProductSpace ComplexConjugate Matrix

/-! ### 1. Edge–Edge, Edge–Bulk, and Bulk–Bulk Reduction to `projectedEdgeInteractionHam` -/

section PerturbationReduction

variable {A B : Type*} [Fintype A] [Fintype B] {T : Matrix B A ℂ}
variable (hT : Function.Injective T.conjTranspose.mulVecLin)

private noncomputable def edgeSiteNumOp (x : A ⊕ B) :
    Module.End ℂ (SpinFermionFock (A ⊕ B)) :=
  ∑ σ : Fin 2, edgeFieldCreate hT σ x ∘ₗ edgeFieldAnnih hT σ x

private noncomputable def bulkSiteDensityOp (x : A ⊕ B) :
    Module.End ℂ (SpinFermionFock (A ⊕ B)) :=
  (∑ σ : Fin 2, bulkFieldCreate hT σ x ∘ₗ bulkFieldAnnih hT σ x) - 1

private noncomputable def edgeBulkCrossOp (x : A ⊕ B) :
    Module.End ℂ (SpinFermionFock (A ⊕ B)) :=
  ∑ σ : Fin 2,
    (edgeFieldCreate hT σ x ∘ₗ bulkFieldAnnih hT σ x +
      bulkFieldCreate hT σ x ∘ₗ edgeFieldAnnih hT σ x)

private lemma edgeSiteNumOp_inr (b : B) : edgeSiteNumOp hT (Sum.inr b) = 0 := by
  simp [edgeSiteNumOp]

private lemma edgeBulkCrossOp_inr (b : B) : edgeBulkCrossOp hT (Sum.inr b) = 0 := by
  simp [edgeBulkCrossOp]

private lemma adjoint_edgeSiteNumOp (x : A ⊕ B) :
    LinearMap.adjoint (edgeSiteNumOp hT x) = edgeSiteNumOp hT x := by
  rw [edgeSiteNumOp, map_sum]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [LinearMap.adjoint_comp, adjoint_edgeFieldAnnih, adjoint_edgeFieldCreate]

private lemma edgeSiteNumOp_inl_gammaStateEmbed (a : A)
    (γ : SpinFermionFock (ChiralEdgeIndex hT)) :
    edgeSiteNumOp hT (Sum.inl a) (gammaStateEmbed hT γ) =
      gammaStateEmbed hT
        (∑ σ : Fin 2, chiralEdgeFieldCreate hT σ a (chiralEdgeFieldAnnih hT σ a γ)) := by
  rw [edgeSiteNumOp, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [LinearMap.comp_apply, edgeFieldAnnih_inl_gammaStateEmbed, edgeFieldCreate_inl_gammaStateEmbed]

private lemma siteChargeDensity_eq_decomp (x : A ⊕ B) :
    siteChargeDensity x =
      edgeSiteNumOp hT x + edgeBulkCrossOp hT x + bulkSiteDensityOp hT x := by
  rw [siteChargeDensity_def, siteElectronNumber_eq_spinHopping, edgeSiteNumOp, edgeBulkCrossOp,
    bulkSiteDensityOp]
  ext v; simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.comp_apply, spinHopping_apply,
    fermionCreate_eq_edgeFieldCreate_add_bulkFieldCreate hT,
    fermionAnnih_eq_edgeFieldAnnih_add_bulkFieldAnnih hT, map_add, one_apply_eq_self]
  simp_rw [Finset.sum_add_distrib]
  abel

private lemma edgeZeroAnnih_comp_bulkFieldAnnih_add (σ ρ : Fin 2) (ℓ : ChiralEdgeIndex hT)
    (y : A ⊕ B) :
    edgeZeroAnnih hT σ ℓ ∘ₗ bulkFieldAnnih hT ρ y +
      bulkFieldAnnih hT ρ y ∘ₗ edgeZeroAnnih hT σ ℓ = 0 := by
  ext w
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.zero_apply,
    bulkFieldAnnih_def]
  simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_add, map_sum]
  rw [add_add_add_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have h1 : (∑ k : B, (edgeZeroAnnih hT σ ℓ (chiralBulkPosWave hT k y • bulkPosAnnih hT ρ k w) +
      chiralBulkPosWave hT k y • bulkPosAnnih hT ρ k (edgeZeroAnnih hT σ ℓ w))) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      rw [map_smul, ← smul_add, add_comm]
      have h := LinearMap.congr_fun (bulkPosAnnih_comp_edgeZeroAnnih_add hT ρ σ k ℓ) w
      rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        LinearMap.zero_apply] at h
      rw [h, smul_zero]
  have h2 : (∑ k : B, (edgeZeroAnnih hT σ ℓ (chiralBulkNegWave hT k y • bulkHoleCreate hT ρ k w) +
      chiralBulkNegWave hT k y • bulkHoleCreate hT ρ k (edgeZeroAnnih hT σ ℓ w))) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      rw [map_smul, ← smul_add, add_comm]
      have h := LinearMap.congr_fun (bulkHoleCreate_comp_edgeZeroAnnih_add hT ρ σ k ℓ) w
      rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        LinearMap.zero_apply] at h
      rw [h, smul_zero]
  rw [h1, h2, add_zero]

private lemma edgeZeroCreate_comp_bulkFieldAnnih_add (σ ρ : Fin 2) (ℓ : ChiralEdgeIndex hT)
    (y : A ⊕ B) :
    edgeZeroCreate hT σ ℓ ∘ₗ bulkFieldAnnih hT ρ y +
      bulkFieldAnnih hT ρ y ∘ₗ edgeZeroCreate hT σ ℓ = 0 := by
  ext w
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.zero_apply,
    bulkFieldAnnih_def]
  simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_add, map_sum]
  rw [add_add_add_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have h1 : (∑ k : B, (edgeZeroCreate hT σ ℓ (chiralBulkPosWave hT k y • bulkPosAnnih hT ρ k w) +
      chiralBulkPosWave hT k y • bulkPosAnnih hT ρ k (edgeZeroCreate hT σ ℓ w))) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      rw [map_smul, ← smul_add, add_comm]
      have h := LinearMap.congr_fun (bulkPosAnnih_comp_edgeZeroCreate_add hT ρ σ k ℓ) w
      rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        LinearMap.zero_apply] at h
      rw [h, smul_zero]
  have h2 : (∑ k : B, (edgeZeroCreate hT σ ℓ
      (chiralBulkNegWave hT k y • bulkHoleCreate hT ρ k w) +
      chiralBulkNegWave hT k y • bulkHoleCreate hT ρ k (edgeZeroCreate hT σ ℓ w))) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      rw [map_smul, ← smul_add, add_comm]
      have h := LinearMap.congr_fun (bulkHoleCreate_comp_edgeZeroCreate_add hT ρ σ k ℓ) w
      rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        LinearMap.zero_apply] at h
      rw [h, smul_zero]
  rw [h1, h2, add_zero]

private lemma edgeZeroAnnih_comp_bulkFieldCreate_add (σ ρ : Fin 2) (ℓ : ChiralEdgeIndex hT)
    (y : A ⊕ B) :
    edgeZeroAnnih hT σ ℓ ∘ₗ bulkFieldCreate hT ρ y +
      bulkFieldCreate hT ρ y ∘ₗ edgeZeroAnnih hT σ ℓ = 0 := by
  ext w
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.zero_apply,
    bulkFieldCreate_def]
  simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_add, map_sum]
  rw [add_add_add_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have h1 : (∑ k : B, (edgeZeroAnnih hT σ ℓ
      (star (chiralBulkPosWave hT k y) • bulkPosCreate hT ρ k w) +
      star (chiralBulkPosWave hT k y) • bulkPosCreate hT ρ k (edgeZeroAnnih hT σ ℓ w))) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      rw [map_smul, ← smul_add, add_comm]
      have h := LinearMap.congr_fun (bulkPosCreate_comp_edgeZeroAnnih_add hT ρ σ k ℓ) w
      rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        LinearMap.zero_apply] at h
      rw [h, smul_zero]
  have h2 : (∑ k : B, (edgeZeroAnnih hT σ ℓ
      (star (chiralBulkNegWave hT k y) • bulkHoleAnnih hT ρ k w) +
      star (chiralBulkNegWave hT k y) • bulkHoleAnnih hT ρ k (edgeZeroAnnih hT σ ℓ w))) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      rw [map_smul, ← smul_add, add_comm]
      have h := LinearMap.congr_fun (bulkHoleAnnih_comp_edgeZeroAnnih_add hT ρ σ k ℓ) w
      rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        LinearMap.zero_apply] at h
      rw [h, smul_zero]
  rw [h1, h2, add_zero]

private lemma edgeZeroCreate_comp_bulkFieldCreate_add (σ ρ : Fin 2) (ℓ : ChiralEdgeIndex hT)
    (y : A ⊕ B) :
    edgeZeroCreate hT σ ℓ ∘ₗ bulkFieldCreate hT ρ y +
      bulkFieldCreate hT ρ y ∘ₗ edgeZeroCreate hT σ ℓ = 0 := by
  ext w
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.zero_apply,
    bulkFieldCreate_def]
  simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_add, map_sum]
  rw [add_add_add_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have h1 : (∑ k : B, (edgeZeroCreate hT σ ℓ
      (star (chiralBulkPosWave hT k y) • bulkPosCreate hT ρ k w) +
      star (chiralBulkPosWave hT k y) • bulkPosCreate hT ρ k (edgeZeroCreate hT σ ℓ w))) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      rw [map_smul, ← smul_add, add_comm]
      have h := LinearMap.congr_fun (bulkPosCreate_comp_edgeZeroCreate_add hT ρ σ k ℓ) w
      rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        LinearMap.zero_apply] at h
      rw [h, smul_zero]
  have h2 : (∑ k : B, (edgeZeroCreate hT σ ℓ
      (star (chiralBulkNegWave hT k y) • bulkHoleAnnih hT ρ k w) +
      star (chiralBulkNegWave hT k y) • bulkHoleAnnih hT ρ k (edgeZeroCreate hT σ ℓ w))) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      rw [map_smul, ← smul_add, add_comm]
      have h := LinearMap.congr_fun (bulkHoleAnnih_comp_edgeZeroCreate_add hT ρ σ k ℓ) w
      rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        LinearMap.zero_apply] at h
      rw [h, smul_zero]
  rw [h1, h2, add_zero]

private lemma edgeFieldAnnih_comp_bulkFieldAnnih (σ ρ : Fin 2) (x y : A ⊕ B)
    (w : SpinFermionFock (A ⊕ B)) :
    edgeFieldAnnih hT σ x (bulkFieldAnnih hT ρ y w) =
      -bulkFieldAnnih hT ρ y (edgeFieldAnnih hT σ x w) := by
  rw [edgeFieldAnnih_def, LinearMap.sum_apply, LinearMap.sum_apply, map_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, ← smul_neg]
  congr 1
  have h := LinearMap.congr_fun (edgeZeroAnnih_comp_bulkFieldAnnih_add hT σ ρ ℓ y) w
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.zero_apply] at h
  exact eq_neg_of_add_eq_zero_left h

private lemma edgeFieldCreate_comp_bulkFieldAnnih (σ ρ : Fin 2) (x y : A ⊕ B)
    (w : SpinFermionFock (A ⊕ B)) :
    edgeFieldCreate hT σ x (bulkFieldAnnih hT ρ y w) =
      -bulkFieldAnnih hT ρ y (edgeFieldCreate hT σ x w) := by
  rw [edgeFieldCreate_def, LinearMap.sum_apply, LinearMap.sum_apply, map_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, ← smul_neg]
  congr 1
  have h := LinearMap.congr_fun (edgeZeroCreate_comp_bulkFieldAnnih_add hT σ ρ ℓ y) w
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.zero_apply] at h
  exact eq_neg_of_add_eq_zero_left h

private lemma edgeFieldAnnih_comp_bulkFieldCreate (σ ρ : Fin 2) (x y : A ⊕ B)
    (w : SpinFermionFock (A ⊕ B)) :
    edgeFieldAnnih hT σ x (bulkFieldCreate hT ρ y w) =
      -bulkFieldCreate hT ρ y (edgeFieldAnnih hT σ x w) := by
  rw [edgeFieldAnnih_def, LinearMap.sum_apply, LinearMap.sum_apply, map_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, ← smul_neg]
  congr 1
  have h := LinearMap.congr_fun (edgeZeroAnnih_comp_bulkFieldCreate_add hT σ ρ ℓ y) w
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.zero_apply] at h
  exact eq_neg_of_add_eq_zero_left h

private lemma edgeFieldCreate_comp_bulkFieldCreate (σ ρ : Fin 2) (x y : A ⊕ B)
    (w : SpinFermionFock (A ⊕ B)) :
    edgeFieldCreate hT σ x (bulkFieldCreate hT ρ y w) =
      -bulkFieldCreate hT ρ y (edgeFieldCreate hT σ x w) := by
  rw [edgeFieldCreate_def, LinearMap.sum_apply, LinearMap.sum_apply, map_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, ← smul_neg]
  congr 1
  have h := LinearMap.congr_fun (edgeZeroCreate_comp_bulkFieldCreate_add hT σ ρ ℓ y) w
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.zero_apply] at h
  exact eq_neg_of_add_eq_zero_left h

private lemma bulkFieldAnnih_comp_edgeFieldCreate (σ ρ : Fin 2) (x y : A ⊕ B)
    (w : SpinFermionFock (A ⊕ B)) :
    bulkFieldAnnih hT σ x (edgeFieldCreate hT ρ y w) =
      -edgeFieldCreate hT ρ y (bulkFieldAnnih hT σ x w) := by
  rw [edgeFieldCreate_comp_bulkFieldAnnih, neg_neg]

private lemma bulkFieldCreate_comp_edgeFieldAnnih (σ ρ : Fin 2) (x y : A ⊕ B)
    (w : SpinFermionFock (A ⊕ B)) :
    bulkFieldCreate hT σ x (edgeFieldAnnih hT ρ y w) =
      -edgeFieldAnnih hT ρ y (bulkFieldCreate hT σ x w) := by
  rw [edgeFieldAnnih_comp_bulkFieldCreate, neg_neg]

private lemma edgeFieldAnnih_comm_bulkSiteDensityOp (σ : Fin 2) (x y : A ⊕ B)
    (w : SpinFermionFock (A ⊕ B)) :
    edgeFieldAnnih hT σ x (bulkSiteDensityOp hT y w) =
      bulkSiteDensityOp hT y (edgeFieldAnnih hT σ x w) := by
  rw [bulkSiteDensityOp, LinearMap.sub_apply, LinearMap.sub_apply, one_apply_eq_self,
    one_apply_eq_self, map_sub, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, edgeFieldAnnih_comp_bulkFieldCreate,
    edgeFieldAnnih_comp_bulkFieldAnnih, map_neg, neg_neg]

private lemma edgeFieldCreate_comm_bulkSiteDensityOp (σ : Fin 2) (x y : A ⊕ B)
    (w : SpinFermionFock (A ⊕ B)) :
    edgeFieldCreate hT σ x (bulkSiteDensityOp hT y w) =
      bulkSiteDensityOp hT y (edgeFieldCreate hT σ x w) := by
  rw [bulkSiteDensityOp, LinearMap.sub_apply, LinearMap.sub_apply, one_apply_eq_self,
    one_apply_eq_self, map_sub, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, edgeFieldCreate_comp_bulkFieldCreate,
    edgeFieldCreate_comp_bulkFieldAnnih, map_neg, neg_neg]

private lemma edgeSiteNumOp_comm_bulkSiteDensityOp (x y : A ⊕ B)
    (w : SpinFermionFock (A ⊕ B)) :
    edgeSiteNumOp hT x (bulkSiteDensityOp hT y w) =
      bulkSiteDensityOp hT y (edgeSiteNumOp hT x w) := by
  rw [edgeSiteNumOp, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, edgeFieldAnnih_comm_bulkSiteDensityOp,
    edgeFieldCreate_comm_bulkSiteDensityOp]

private lemma inner_gammaStateEmbed_edgeSiteNum_cross (x y : A ⊕ B)
    (γ γ' : SpinFermionFock (ChiralEdgeIndex hT)) :
    ⟪gammaStateEmbed hT γ, (edgeSiteNumOp hT x ∘ₗ edgeBulkCrossOp hT y) (gammaStateEmbed hT γ')⟫_ℂ =
      0 := by
  rcases x with a | b
  · rw [LinearMap.comp_apply, ← LinearMap.adjoint_inner_left, adjoint_edgeSiteNumOp,
      edgeSiteNumOp_inl_gammaStateEmbed, edgeBulkCrossOp, LinearMap.sum_apply, inner_sum]
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, inner_add_right]
    rcases y with a' | b'
    · rw [← LinearMap.adjoint_inner_left, adjoint_edgeFieldCreate,
        edgeFieldAnnih_inl_gammaStateEmbed, inner_gammaStateEmbed_bulkFieldAnnih, zero_add]
      rw [edgeFieldAnnih_inl_gammaStateEmbed, inner_gammaStateEmbed_bulkFieldCreate]
    · simp
  · rw [edgeSiteNumOp_inr, LinearMap.zero_comp, LinearMap.zero_apply, inner_zero_right]

private lemma inner_gammaStateEmbed_cross_edgeSiteNum (x y : A ⊕ B)
    (γ γ' : SpinFermionFock (ChiralEdgeIndex hT)) :
    ⟪gammaStateEmbed hT γ, (edgeBulkCrossOp hT x ∘ₗ edgeSiteNumOp hT y) (gammaStateEmbed hT γ')⟫_ℂ =
      0 := by
  rcases y with a' | b'
  · rw [LinearMap.comp_apply, edgeSiteNumOp_inl_gammaStateEmbed, edgeBulkCrossOp,
      LinearMap.sum_apply, inner_sum]
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, inner_add_right]
    rcases x with a | b
    · rw [← LinearMap.adjoint_inner_left, adjoint_edgeFieldCreate,
        edgeFieldAnnih_inl_gammaStateEmbed, inner_gammaStateEmbed_bulkFieldAnnih, zero_add]
      rw [edgeFieldAnnih_inl_gammaStateEmbed, inner_gammaStateEmbed_bulkFieldCreate]
    · simp
  · rw [edgeSiteNumOp_inr, LinearMap.comp_zero, LinearMap.zero_apply, inner_zero_right]

private lemma adjoint_bulkSiteDensityOp (x : A ⊕ B) :
    LinearMap.adjoint (bulkSiteDensityOp hT x) = bulkSiteDensityOp hT x := by
  rw [bulkSiteDensityOp, map_sub, map_sum]
  have h1 : LinearMap.adjoint (1 : Module.End ℂ (SpinFermionFock (A ⊕ B))) = 1 :=
    LinearMap.ext fun u ↦ ext_inner_left ℂ fun v ↦ by simp
  rw [h1]; congr 1; refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [LinearMap.adjoint_comp, adjoint_bulkFieldAnnih, adjoint_bulkFieldCreate]

private lemma adjoint_edgeBulkCrossOp (x : A ⊕ B) :
    LinearMap.adjoint (edgeBulkCrossOp hT x) = edgeBulkCrossOp hT x := by
  rw [edgeBulkCrossOp, map_sum]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [map_add, LinearMap.adjoint_comp, LinearMap.adjoint_comp, adjoint_bulkFieldAnnih,
    adjoint_edgeFieldCreate, adjoint_edgeFieldAnnih, adjoint_bulkFieldCreate, add_comm]

private lemma inner_gammaStateEmbed_cross_bulkDensity (x y : A ⊕ B)
    (γ γ' : SpinFermionFock (ChiralEdgeIndex hT)) :
    ⟪gammaStateEmbed hT γ,
        (edgeBulkCrossOp hT x ∘ₗ bulkSiteDensityOp hT y) (gammaStateEmbed hT γ')⟫_ℂ = 0 := by
  rcases x with a | b
  · rw [LinearMap.comp_apply, edgeBulkCrossOp, LinearMap.sum_apply, inner_sum]
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, inner_add_right,
      ← LinearMap.adjoint_inner_left, adjoint_edgeFieldCreate, edgeFieldAnnih_inl_gammaStateEmbed,
      edgeFieldAnnih_comm_bulkSiteDensityOp, edgeFieldAnnih_inl_gammaStateEmbed]
    dsimp only [bulkSiteDensityOp]
    rw [inner_gammaStateEmbed_bulkFieldAnnih_bulkDensity,
      inner_gammaStateEmbed_bulkFieldCreate_bulkDensity, add_zero]
  · rw [edgeBulkCrossOp_inr, LinearMap.zero_comp, LinearMap.zero_apply, inner_zero_right]

private lemma inner_gammaStateEmbed_bulkDensity_cross (x y : A ⊕ B)
    (γ γ' : SpinFermionFock (ChiralEdgeIndex hT)) :
    ⟪gammaStateEmbed hT γ,
        (bulkSiteDensityOp hT x ∘ₗ edgeBulkCrossOp hT y) (gammaStateEmbed hT γ')⟫_ℂ = 0 := by
  rw [← inner_conj_symm, ← LinearMap.adjoint_inner_right, LinearMap.adjoint_comp,
    adjoint_bulkSiteDensityOp, adjoint_edgeBulkCrossOp, inner_gammaStateEmbed_cross_bulkDensity,
    map_zero]

private lemma inner_gammaStateEmbed_cross_cross (x y : A ⊕ B)
    (γ γ' : SpinFermionFock (ChiralEdgeIndex hT)) :
    ⟪gammaStateEmbed hT γ,
        (edgeBulkCrossOp hT x ∘ₗ edgeBulkCrossOp hT y) (gammaStateEmbed hT γ')⟫_ℂ =
      match x, y with
      | Sum.inl a, Sum.inl a' =>
          ∑ σ : Fin 2, ∑ ρ : Fin 2, ⟪gammaStateEmbed hT γ,
            (edgeFieldCreate hT σ (Sum.inl a) ∘ₗ bulkFieldAnnih hT σ (Sum.inl a) ∘ₗ
              bulkFieldCreate hT ρ (Sum.inl a') ∘ₗ edgeFieldAnnih hT ρ (Sum.inl a') +
            bulkFieldCreate hT σ (Sum.inl a) ∘ₗ edgeFieldAnnih hT σ (Sum.inl a) ∘ₗ
              edgeFieldCreate hT ρ (Sum.inl a') ∘ₗ bulkFieldAnnih hT ρ (Sum.inl a'))
              (gammaStateEmbed hT γ')⟫_ℂ
      | _, _ => 0 := by
  rcases x with a | b <;> rcases y with a' | b'
  · rw [LinearMap.comp_apply, edgeBulkCrossOp, LinearMap.sum_apply, inner_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [edgeBulkCrossOp, LinearMap.sum_apply, map_sum, inner_sum]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add, inner_add_right]
    have h1 : ⟪gammaStateEmbed hT γ, edgeFieldCreate hT σ (Sum.inl a)
        (bulkFieldAnnih hT σ (Sum.inl a) (edgeFieldCreate hT ρ (Sum.inl a')
          (bulkFieldAnnih hT ρ (Sum.inl a') (gammaStateEmbed hT γ'))))⟫_ℂ = 0 := by
      rw [← LinearMap.adjoint_inner_left, adjoint_edgeFieldCreate,
        edgeFieldAnnih_inl_gammaStateEmbed, bulkFieldAnnih_comp_edgeFieldCreate, inner_neg_right,
        ← LinearMap.adjoint_inner_left, adjoint_edgeFieldCreate,
        edgeFieldAnnih_inl_gammaStateEmbed, bulkFieldAnnih_gammaStateEmbed, map_sum,
        inner_sum]
      exact neg_eq_zero.mpr (Finset.sum_eq_zero fun k _ ↦ by
        rw [map_smul, inner_smul_right, inner_gammaStateEmbed_bulkFieldAnnih_bulkHoleCreate,
          mul_zero])
    have h2 : ⟪gammaStateEmbed hT γ, bulkFieldCreate hT σ (Sum.inl a)
        (edgeFieldAnnih hT σ (Sum.inl a) (bulkFieldCreate hT ρ (Sum.inl a')
          (edgeFieldAnnih hT ρ (Sum.inl a') (gammaStateEmbed hT γ'))))⟫_ℂ = 0 := by
      rw [edgeFieldAnnih_inl_gammaStateEmbed, edgeFieldAnnih_comp_bulkFieldCreate, map_neg,
        inner_neg_right, edgeFieldAnnih_inl_gammaStateEmbed, bulkFieldCreate_gammaStateEmbed,
        map_sum, inner_sum]
      exact neg_eq_zero.mpr (Finset.sum_eq_zero fun k _ ↦ by
        rw [map_smul, inner_smul_right, inner_gammaStateEmbed_bulkFieldCreate_bulkPosCreate,
          mul_zero])
    rw [h1, h2, zero_add, add_zero, add_comm]
  all_goals simp [edgeBulkCrossOp_inr]

/-- Edge–edge sector matrix element
`\langle \gamma | H_{\mathrm{int}} | \gamma' \rangle_{\mathrm{edge-edge}}` (`(\ref{ee})`)
in the Dirac-sea `\gamma`-subspace. -/
noncomputable def edgeEdgeInteractionInner (V : A ⊕ B → A ⊕ B → ℝ)
    (γ γ' : SpinFermionFock (ChiralEdgeIndex hT)) : ℂ :=
  (2 : ℂ)⁻¹ * ∑ a : A, ∑ a' : A, (V (Sum.inl a) (Sum.inl a') : ℂ) *
    ∑ σ : Fin 2, ∑ ρ : Fin 2,
      ⟪gammaStateEmbed hT γ,
        (edgeFieldCreate hT σ (Sum.inl a) ∘ₗ edgeFieldAnnih hT σ (Sum.inl a) ∘ₗ
          edgeFieldCreate hT ρ (Sum.inl a') ∘ₗ edgeFieldAnnih hT ρ (Sum.inl a'))
          (gammaStateEmbed hT γ')⟫_ℂ

/-- Edge–bulk sector matrix element
`\langle \gamma | H_{\mathrm{int}} | \gamma' \rangle_{\mathrm{edge-bulk}}` (`(\ref{eb})`)
in the Dirac-sea `\gamma`-subspace. -/
noncomputable def edgeBulkInteractionInner (V : A ⊕ B → A ⊕ B → ℝ)
    (γ γ' : SpinFermionFock (ChiralEdgeIndex hT)) : ℂ :=
  ⟪gammaStateEmbed hT γ,
    ((∑ a : A, ∑ y : A ⊕ B, (V (Sum.inl a) y : ℂ) •
        ((∑ σ : Fin 2, edgeFieldCreate hT σ (Sum.inl a) ∘ₗ edgeFieldAnnih hT σ (Sum.inl a)) ∘ₗ
          ((∑ ρ : Fin 2, bulkFieldCreate hT ρ y ∘ₗ bulkFieldAnnih hT ρ y) - 1) :
          Module.End ℂ (SpinFermionFock (A ⊕ B)))) +
      (2 : ℂ)⁻¹ • ∑ a : A, ∑ a' : A, (V (Sum.inl a) (Sum.inl a') : ℂ) •
        ∑ σ : Fin 2, ∑ ρ : Fin 2,
          (edgeFieldCreate hT σ (Sum.inl a) ∘ₗ bulkFieldAnnih hT σ (Sum.inl a) ∘ₗ
            bulkFieldCreate hT ρ (Sum.inl a') ∘ₗ edgeFieldAnnih hT ρ (Sum.inl a') +
          bulkFieldCreate hT σ (Sum.inl a) ∘ₗ edgeFieldAnnih hT σ (Sum.inl a) ∘ₗ
            edgeFieldCreate hT ρ (Sum.inl a') ∘ₗ bulkFieldAnnih hT ρ (Sum.inl a')))
      (gammaStateEmbed hT γ')⟫_ℂ

/-- Repaired bulk–bulk sector matrix element
`\langle \gamma | H_{\mathrm{int}} | \gamma' \rangle_{\mathrm{bulk-bulk}}` (`(\ref{bb})`) without
the extraneous `+ E_0 \delta_{\gamma,\gamma'}` term. -/
noncomputable def bulkBulkInteractionInner (V : A ⊕ B → A ⊕ B → ℝ)
    (γ γ' : SpinFermionFock (ChiralEdgeIndex hT)) : ℂ :=
  (2 : ℂ)⁻¹ * ∑ x : A ⊕ B, ∑ y : A ⊕ B, (V x y : ℂ) *
    ⟪gammaStateEmbed hT γ,
      (((∑ σ : Fin 2, bulkFieldCreate hT σ x ∘ₗ bulkFieldAnnih hT σ x) - 1) ∘ₗ
        ((∑ ρ : Fin 2, bulkFieldCreate hT ρ y ∘ₗ bulkFieldAnnih hT ρ y) - 1))
        (gammaStateEmbed hT γ')⟫_ℂ

/-- Exact three-sector decomposition `(\ref{sum})` of `fockInteractionHam V` in the Dirac-sea
`\gamma`-subspace:
`\langle \gamma | H_{\mathrm{int}} | \gamma' \rangle =
\langle \gamma | H_{\mathrm{int}} | \gamma' \rangle_{\mathrm{edge-edge}} +
\langle \gamma | H_{\mathrm{int}} | \gamma' \rangle_{\mathrm{edge-bulk}} +
\langle \gamma | H_{\mathrm{int}} | \gamma' \rangle_{\mathrm{bulk-bulk}}`. -/
theorem fockInteractionHam_gamma_inner_eq_sum {V : A ⊕ B → A ⊕ B → ℝ}
    (hV : ∀ x y, V x y = V y x) (γ γ' : SpinFermionFock (ChiralEdgeIndex hT)) :
    ⟪gammaStateEmbed hT γ, fockInteractionHam V (gammaStateEmbed hT γ')⟫_ℂ =
      edgeEdgeInteractionInner hT V γ γ' +
        edgeBulkInteractionInner hT V γ γ' +
        bulkBulkInteractionInner hT V γ γ' := by
  have hpair (x y : A ⊕ B) :
      ⟪gammaStateEmbed hT γ, (siteChargeDensity x ∘ₗ siteChargeDensity y)
        (gammaStateEmbed hT γ')⟫_ℂ =
      ⟪gammaStateEmbed hT γ, (edgeSiteNumOp hT x ∘ₗ edgeSiteNumOp hT y)
        (gammaStateEmbed hT γ')⟫_ℂ +
      ⟪gammaStateEmbed hT γ, (edgeSiteNumOp hT x ∘ₗ bulkSiteDensityOp hT y)
        (gammaStateEmbed hT γ')⟫_ℂ +
      ⟪gammaStateEmbed hT γ, (bulkSiteDensityOp hT x ∘ₗ edgeSiteNumOp hT y)
        (gammaStateEmbed hT γ')⟫_ℂ +
      ⟪gammaStateEmbed hT γ, (edgeBulkCrossOp hT x ∘ₗ edgeBulkCrossOp hT y)
        (gammaStateEmbed hT γ')⟫_ℂ +
      ⟪gammaStateEmbed hT γ, (bulkSiteDensityOp hT x ∘ₗ bulkSiteDensityOp hT y)
        (gammaStateEmbed hT γ')⟫_ℂ := by
    have hmul : siteChargeDensity x ∘ₗ siteChargeDensity y =
        edgeSiteNumOp hT x ∘ₗ edgeSiteNumOp hT y +
        edgeSiteNumOp hT x ∘ₗ edgeBulkCrossOp hT y +
        edgeSiteNumOp hT x ∘ₗ bulkSiteDensityOp hT y +
        edgeBulkCrossOp hT x ∘ₗ edgeSiteNumOp hT y +
        edgeBulkCrossOp hT x ∘ₗ edgeBulkCrossOp hT y +
        edgeBulkCrossOp hT x ∘ₗ bulkSiteDensityOp hT y +
        bulkSiteDensityOp hT x ∘ₗ edgeSiteNumOp hT y +
        bulkSiteDensityOp hT x ∘ₗ edgeBulkCrossOp hT y +
        bulkSiteDensityOp hT x ∘ₗ bulkSiteDensityOp hT y := by
      rw [siteChargeDensity_eq_decomp hT x, siteChargeDensity_eq_decomp hT y]
      ext v; simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add]; abel
    rw [hmul, LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply,
      LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply,
      LinearMap.add_apply, inner_add_right, inner_add_right, inner_add_right, inner_add_right,
      inner_add_right, inner_add_right, inner_add_right, inner_add_right,
      inner_gammaStateEmbed_edgeSiteNum_cross, inner_gammaStateEmbed_cross_edgeSiteNum,
      inner_gammaStateEmbed_cross_bulkDensity, inner_gammaStateEmbed_bulkDensity_cross]
    ring
  have hsymm_eb :
      (2 : ℂ)⁻¹ * ∑ x : A ⊕ B, ∑ y : A ⊕ B, (V x y : ℂ) *
        (⟪gammaStateEmbed hT γ, (edgeSiteNumOp hT x ∘ₗ bulkSiteDensityOp hT y)
          (gammaStateEmbed hT γ')⟫_ℂ +
        ⟪gammaStateEmbed hT γ, (bulkSiteDensityOp hT x ∘ₗ edgeSiteNumOp hT y)
          (gammaStateEmbed hT γ')⟫_ℂ) =
      ∑ a : A, ∑ y : A ⊕ B, (V (Sum.inl a) y : ℂ) *
        ⟪gammaStateEmbed hT γ, (edgeSiteNumOp hT (Sum.inl a) ∘ₗ bulkSiteDensityOp hT y)
          (gammaStateEmbed hT γ')⟫_ℂ := by
    have hcomm : (∑ x : A ⊕ B, ∑ y : A ⊕ B, (V x y : ℂ) *
        ⟪gammaStateEmbed hT γ, (bulkSiteDensityOp hT x ∘ₗ edgeSiteNumOp hT y)
          (gammaStateEmbed hT γ')⟫_ℂ) =
        ∑ x : A ⊕ B, ∑ y : A ⊕ B, (V x y : ℂ) *
          ⟪gammaStateEmbed hT γ, (edgeSiteNumOp hT x ∘ₗ bulkSiteDensityOp hT y)
            (gammaStateEmbed hT γ')⟫_ℂ := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      rw [hV y x, LinearMap.comp_apply, LinearMap.comp_apply, edgeSiteNumOp_comm_bulkSiteDensityOp]
    have hsplit : (∑ x : A ⊕ B, ∑ y : A ⊕ B, (V x y : ℂ) *
        ⟪gammaStateEmbed hT γ, (edgeSiteNumOp hT x ∘ₗ bulkSiteDensityOp hT y)
          (gammaStateEmbed hT γ')⟫_ℂ) =
        ∑ a : A, ∑ y : A ⊕ B, (V (Sum.inl a) y : ℂ) *
          ⟪gammaStateEmbed hT γ, (edgeSiteNumOp hT (Sum.inl a) ∘ₗ bulkSiteDensityOp hT y)
            (gammaStateEmbed hT γ')⟫_ℂ := by
      rw [Fintype.sum_sum_type]; simp [edgeSiteNumOp_inr]
    simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hcomm, ← two_mul, ← mul_assoc, inv_mul_cancel₀ (OfNat.ofNat_ne_zero 2), one_mul, hsplit]
  have hee : (2 : ℂ)⁻¹ * ∑ x : A ⊕ B, ∑ y : A ⊕ B, (V x y : ℂ) *
      ⟪gammaStateEmbed hT γ, (edgeSiteNumOp hT x ∘ₗ edgeSiteNumOp hT y)
        (gammaStateEmbed hT γ')⟫_ℂ = edgeEdgeInteractionInner hT V γ γ' := by
    rw [edgeEdgeInteractionInner]; congr 1
    rw [Fintype.sum_sum_type]
    have hb : (∑ b : B, ∑ y : A ⊕ B, (V (Sum.inr b) y : ℂ) *
        ⟪gammaStateEmbed hT γ, (edgeSiteNumOp hT (Sum.inr b) ∘ₗ edgeSiteNumOp hT y)
          (gammaStateEmbed hT γ')⟫_ℂ) = 0 := by simp [edgeSiteNumOp_inr]
    rw [hb, add_zero]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Fintype.sum_sum_type]
    have hb' : (∑ b' : B, (V (Sum.inl a) (Sum.inr b') : ℂ) *
        ⟪gammaStateEmbed hT γ, (edgeSiteNumOp hT (Sum.inl a) ∘ₗ edgeSiteNumOp hT (Sum.inr b'))
          (gammaStateEmbed hT γ')⟫_ℂ) = 0 := by simp [edgeSiteNumOp_inr]
    rw [hb', add_zero]; refine Finset.sum_congr rfl fun a' _ ↦ ?_
    congr 1; rw [edgeSiteNumOp, edgeSiteNumOp]
    simp only [LinearMap.comp_apply]
    rw [LinearMap.sum_apply, inner_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [LinearMap.sum_apply, map_sum, inner_sum]
    exact Finset.sum_congr rfl fun ρ _ ↦ rfl
  have hcc : (2 : ℂ)⁻¹ * ∑ x : A ⊕ B, ∑ y : A ⊕ B, (V x y : ℂ) *
      ⟪gammaStateEmbed hT γ, (edgeBulkCrossOp hT x ∘ₗ edgeBulkCrossOp hT y)
        (gammaStateEmbed hT γ')⟫_ℂ =
      (2 : ℂ)⁻¹ * ∑ a : A, ∑ a' : A, (V (Sum.inl a) (Sum.inl a') : ℂ) *
        ∑ σ : Fin 2, ∑ ρ : Fin 2, ⟪gammaStateEmbed hT γ,
          (edgeFieldCreate hT σ (Sum.inl a) ∘ₗ bulkFieldAnnih hT σ (Sum.inl a) ∘ₗ
            bulkFieldCreate hT ρ (Sum.inl a') ∘ₗ edgeFieldAnnih hT ρ (Sum.inl a') +
          bulkFieldCreate hT σ (Sum.inl a) ∘ₗ edgeFieldAnnih hT σ (Sum.inl a) ∘ₗ
            edgeFieldCreate hT ρ (Sum.inl a') ∘ₗ bulkFieldAnnih hT ρ (Sum.inl a'))
            (gammaStateEmbed hT γ')⟫_ℂ := by
    congr 1; rw [Fintype.sum_sum_type]
    have hb : (∑ b : B, ∑ y : A ⊕ B, (V (Sum.inr b) y : ℂ) *
        ⟪gammaStateEmbed hT γ, (edgeBulkCrossOp hT (Sum.inr b) ∘ₗ edgeBulkCrossOp hT y)
          (gammaStateEmbed hT γ')⟫_ℂ) = 0 := by simp [edgeBulkCrossOp_inr]
    rw [hb, add_zero]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Fintype.sum_sum_type]
    have hb' : (∑ b' : B, (V (Sum.inl a) (Sum.inr b') : ℂ) *
        ⟪gammaStateEmbed hT γ, (edgeBulkCrossOp hT (Sum.inl a) ∘ₗ edgeBulkCrossOp hT (Sum.inr b'))
          (gammaStateEmbed hT γ')⟫_ℂ) = 0 := by simp [edgeBulkCrossOp_inr]
    rw [hb', add_zero]; refine Finset.sum_congr rfl fun a' _ ↦ ?_
    rw [inner_gammaStateEmbed_cross_cross]
  rw [fockInteractionHam_def, LinearMap.smul_apply, inner_smul_right, LinearMap.sum_apply,
    inner_sum]
  simp_rw [LinearMap.sum_apply, inner_sum, LinearMap.smul_apply, inner_smul_right, hpair]
  have hexp : (2 : ℂ)⁻¹ * ∑ x : A ⊕ B, ∑ y : A ⊕ B, (V x y : ℂ) *
      (⟪gammaStateEmbed hT γ, (edgeSiteNumOp hT x ∘ₗ edgeSiteNumOp hT y)
        (gammaStateEmbed hT γ')⟫_ℂ +
      ⟪gammaStateEmbed hT γ, (edgeSiteNumOp hT x ∘ₗ bulkSiteDensityOp hT y)
        (gammaStateEmbed hT γ')⟫_ℂ +
      ⟪gammaStateEmbed hT γ, (bulkSiteDensityOp hT x ∘ₗ edgeSiteNumOp hT y)
        (gammaStateEmbed hT γ')⟫_ℂ +
      ⟪gammaStateEmbed hT γ, (edgeBulkCrossOp hT x ∘ₗ edgeBulkCrossOp hT y)
        (gammaStateEmbed hT γ')⟫_ℂ +
      ⟪gammaStateEmbed hT γ, (bulkSiteDensityOp hT x ∘ₗ bulkSiteDensityOp hT y)
        (gammaStateEmbed hT γ')⟫_ℂ) =
      ((2 : ℂ)⁻¹ * ∑ x : A ⊕ B, ∑ y : A ⊕ B, (V x y : ℂ) *
        ⟪gammaStateEmbed hT γ, (edgeSiteNumOp hT x ∘ₗ edgeSiteNumOp hT y)
          (gammaStateEmbed hT γ')⟫_ℂ) +
      ((2 : ℂ)⁻¹ * ∑ x : A ⊕ B, ∑ y : A ⊕ B, (V x y : ℂ) *
        (⟪gammaStateEmbed hT γ, (edgeSiteNumOp hT x ∘ₗ bulkSiteDensityOp hT y)
          (gammaStateEmbed hT γ')⟫_ℂ +
        ⟪gammaStateEmbed hT γ, (bulkSiteDensityOp hT x ∘ₗ edgeSiteNumOp hT y)
          (gammaStateEmbed hT γ')⟫_ℂ) +
      (2 : ℂ)⁻¹ * ∑ x : A ⊕ B, ∑ y : A ⊕ B, (V x y : ℂ) *
        ⟪gammaStateEmbed hT γ, (edgeBulkCrossOp hT x ∘ₗ edgeBulkCrossOp hT y)
          (gammaStateEmbed hT γ')⟫_ℂ) +
      bulkBulkInteractionInner hT V γ γ' := by
    rw [bulkBulkInteractionInner]
    dsimp only [bulkSiteDensityOp]
    simp_rw [mul_add, Finset.sum_add_distrib]
    ring
  rw [hexp, hee, hsymm_eb, hcc]; congr 1; congr 1
  rw [edgeBulkInteractionInner, LinearMap.add_apply, inner_add_right, LinearMap.sum_apply,
    inner_sum, LinearMap.smul_apply, inner_smul_right, LinearMap.sum_apply, inner_sum]
  congr 1
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [LinearMap.sum_apply, inner_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [LinearMap.smul_apply, inner_smul_right]; rfl
  · congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [LinearMap.sum_apply, inner_sum]
    refine Finset.sum_congr rfl fun a' _ ↦ ?_
    rw [LinearMap.smul_apply, inner_smul_right]; congr 1
    rw [LinearMap.sum_apply, inner_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [LinearMap.sum_apply, inner_sum]

/-- Evaluation `(\ref{int22})` of the edge–bulk matrix element in the Dirac-sea `\gamma`-subspace.
-/
theorem edgeBulkInteractionInner_eq {V : A ⊕ B → A ⊕ B → ℝ} (hV : ∀ x y, V x y = V y x)
    (γ γ' : SpinFermionFock (ChiralEdgeIndex hT)) :
    edgeBulkInteractionInner hT V γ γ' =
      (-∑ a : A, ∑ a' : A, (V (Sum.inl a) (Sum.inl a') : ℂ) * chiralEdgeProjector hT a' a' *
        ∑ σ : Fin 2, ⟪gammaStateEmbed hT γ,
          (edgeFieldCreate hT σ (Sum.inl a) ∘ₗ edgeFieldAnnih hT σ (Sum.inl a))
            (gammaStateEmbed hT γ')⟫_ℂ) +
      (((2 : ℂ)⁻¹ * ∑ a : A, (V (Sum.inl a) (Sum.inl a) : ℂ) * chiralEdgeProjector hT a a) -
        (2 : ℂ)⁻¹ * ∑ a : A, ∑ a' : A, (V (Sum.inl a) (Sum.inl a') : ℂ) *
          ((‖chiralEdgeProjector hT a a'‖ ^ 2 : ℝ) : ℂ)) * ⟪γ, γ'⟫_ℂ := by
  classical
  have hdir : ⟪gammaStateEmbed hT γ, (∑ a : A, ∑ y : A ⊕ B, (V (Sum.inl a) y : ℂ) •
      (edgeSiteNumOp hT (Sum.inl a) ∘ₗ bulkSiteDensityOp hT y)) (gammaStateEmbed hT γ')⟫_ℂ =
      -∑ a : A, ∑ a' : A, (V (Sum.inl a) (Sum.inl a') : ℂ) * chiralEdgeProjector hT a' a' *
        ∑ σ : Fin 2, ⟪gammaStateEmbed hT γ,
          (edgeFieldCreate hT σ (Sum.inl a) ∘ₗ edgeFieldAnnih hT σ (Sum.inl a))
            (gammaStateEmbed hT γ')⟫_ℂ := by
    rw [LinearMap.sum_apply, inner_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [LinearMap.sum_apply, inner_sum, Fintype.sum_sum_type, ← Finset.sum_neg_distrib]
    have hb : (∑ b : B, ⟪gammaStateEmbed hT γ, ((V (Sum.inl a) (Sum.inr b) : ℂ) •
        (edgeSiteNumOp hT (Sum.inl a) ∘ₗ bulkSiteDensityOp hT (Sum.inr b)))
          (gammaStateEmbed hT γ')⟫_ℂ) = 0 :=
      Finset.sum_eq_zero fun b _ ↦ by
        rw [LinearMap.smul_apply, inner_smul_right, LinearMap.comp_apply,
          ← LinearMap.adjoint_inner_left, adjoint_edgeSiteNumOp, edgeSiteNumOp_inl_gammaStateEmbed,
          bulkSiteDensityOp, inner_gammaStateEmbed_bulkDensity_inr, mul_zero]
    rw [hb, add_zero]; refine Finset.sum_congr rfl fun a' _ ↦ ?_
    rw [LinearMap.smul_apply, inner_smul_right, LinearMap.comp_apply,
      ← LinearMap.adjoint_inner_left, adjoint_edgeSiteNumOp, edgeSiteNumOp_inl_gammaStateEmbed,
      bulkSiteDensityOp, inner_gammaStateEmbed_bulkDensity_inl, sum_inner]
    have hsum : (∑ σ : Fin 2, ⟪chiralEdgeFieldCreate hT σ a (chiralEdgeFieldAnnih hT σ a γ),
        γ'⟫_ℂ) = ∑ σ : Fin 2, ⟪gammaStateEmbed hT γ,
          (edgeFieldCreate hT σ (Sum.inl a) ∘ₗ edgeFieldAnnih hT σ (Sum.inl a))
            (gammaStateEmbed hT γ')⟫_ℂ := by
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      simp only [LinearMap.comp_apply]
      rw [edgeFieldAnnih_inl_gammaStateEmbed, edgeFieldCreate_inl_gammaStateEmbed,
        (gammaStateEmbed hT).inner_map_map]
      conv_lhs => rw [← LinearMap.adjoint_inner_right, adjoint_chiralEdgeFieldCreate]
      conv_rhs => rw [← LinearMap.adjoint_inner_left, adjoint_chiralEdgeFieldCreate]
    rw [hsum]; ring
  have hexch : (2 : ℂ)⁻¹ * ⟪gammaStateEmbed hT γ, (∑ a : A, ∑ a' : A,
      (V (Sum.inl a) (Sum.inl a') : ℂ) • ∑ σ : Fin 2, ∑ ρ : Fin 2,
        (edgeFieldCreate hT σ (Sum.inl a) ∘ₗ bulkFieldAnnih hT σ (Sum.inl a) ∘ₗ
          bulkFieldCreate hT ρ (Sum.inl a') ∘ₗ edgeFieldAnnih hT ρ (Sum.inl a') +
        bulkFieldCreate hT σ (Sum.inl a) ∘ₗ edgeFieldAnnih hT σ (Sum.inl a) ∘ₗ
          edgeFieldCreate hT ρ (Sum.inl a') ∘ₗ bulkFieldAnnih hT ρ (Sum.inl a')))
        (gammaStateEmbed hT γ')⟫_ℂ =
      (((2 : ℂ)⁻¹ * ∑ a : A, (V (Sum.inl a) (Sum.inl a) : ℂ) * chiralEdgeProjector hT a a) -
        (2 : ℂ)⁻¹ * ∑ a : A, ∑ a' : A, (V (Sum.inl a) (Sum.inl a') : ℂ) *
          ((‖chiralEdgeProjector hT a a'‖ ^ 2 : ℝ) : ℂ)) * ⟪γ, γ'⟫_ℂ := by
    let T1 (a a' : A) (σ ρ : Fin 2) : ℂ :=
      ⟪gammaStateEmbed hT γ, (edgeFieldCreate hT σ (Sum.inl a) ∘ₗ
        bulkFieldAnnih hT σ (Sum.inl a) ∘ₗ bulkFieldCreate hT ρ (Sum.inl a') ∘ₗ
        edgeFieldAnnih hT ρ (Sum.inl a')) (gammaStateEmbed hT γ')⟫_ℂ
    let T2 (a a' : A) (σ ρ : Fin 2) : ℂ :=
      ⟪gammaStateEmbed hT γ, (bulkFieldCreate hT σ (Sum.inl a) ∘ₗ
        edgeFieldAnnih hT σ (Sum.inl a) ∘ₗ edgeFieldCreate hT ρ (Sum.inl a') ∘ₗ
        bulkFieldAnnih hT ρ (Sum.inl a')) (gammaStateEmbed hT γ')⟫_ℂ
    have hT1 (a a' : A) (σ ρ : Fin 2) : T1 a a' σ ρ =
        (if σ = ρ then (2 : ℂ)⁻¹ * ((if a = a' then (1 : ℂ) else 0) -
          chiralEdgeProjector hT a a') *
          ⟪γ, chiralEdgeFieldCreate hT σ a (chiralEdgeFieldAnnih hT ρ a' γ')⟫_ℂ else 0) := by
      dsimp only [T1]; simp only [LinearMap.comp_apply]
      rw [← LinearMap.adjoint_inner_left, adjoint_edgeFieldCreate,
        edgeFieldAnnih_inl_gammaStateEmbed, edgeFieldAnnih_inl_gammaStateEmbed,
        inner_gammaStateEmbed_bulkFieldAnnih_bulkFieldCreate_inl,
        ← LinearMap.adjoint_inner_right, adjoint_chiralEdgeFieldAnnih]
      by_cases hσ : σ = ρ <;> simp [hσ]
    have hT2 (a a' : A) (σ ρ : Fin 2) : T2 a a' σ ρ =
        (if σ = ρ then (2 : ℂ)⁻¹ * ((if a = a' then (1 : ℂ) else 0) -
          chiralEdgeProjector hT a' a) *
          (chiralEdgeProjector hT a a' * ⟪γ, γ'⟫_ℂ -
            ⟪γ, chiralEdgeFieldCreate hT ρ a' (chiralEdgeFieldAnnih hT σ a γ')⟫_ℂ) else 0) := by
      dsimp only [T2]; simp only [LinearMap.comp_apply]
      rw [edgeFieldCreate_comp_bulkFieldAnnih, map_neg,
        edgeFieldAnnih_comp_bulkFieldAnnih, neg_neg, edgeFieldCreate_inl_gammaStateEmbed,
        edgeFieldAnnih_inl_gammaStateEmbed,
        inner_gammaStateEmbed_bulkFieldCreate_bulkFieldAnnih_inl]
      by_cases hσ : σ = ρ
      · subst hσ; simp only [ite_true]
        have hcar := congrArg (⟪γ, ·⟫_ℂ)
          (chiralEdgeFieldCreate_chiralEdgeFieldAnnih_add hT σ σ a' a γ')
        rw [inner_add_right, inner_smul_right, ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hcar
        have heq : ⟪γ, chiralEdgeFieldAnnih hT σ a (chiralEdgeFieldCreate hT σ a' γ')⟫_ℂ =
            chiralEdgeProjector hT a a' * ⟪γ, γ'⟫_ℂ -
              ⟪γ, chiralEdgeFieldCreate hT σ a' (chiralEdgeFieldAnnih hT σ a γ')⟫_ℂ :=
          eq_sub_of_add_eq' hcar
        rw [heq]
      · simp [hσ]
    have hswap : (∑ a : A, ∑ a' : A, (V (Sum.inl a) (Sum.inl a') : ℂ) *
        ∑ σ : Fin 2, ∑ ρ : Fin 2, T1 a a' σ ρ) =
        ∑ a : A, ∑ a' : A, (V (Sum.inl a) (Sum.inl a') : ℂ) *
          ∑ σ : Fin 2, ∑ ρ : Fin 2, T1 a' a ρ σ := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a' _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
      rw [hV (Sum.inl a) (Sum.inl a')]; congr 1
      rw [Finset.sum_comm]
    have hcomb (a a' : A) :
        (∑ σ : Fin 2, ∑ ρ : Fin 2, (T1 a' a ρ σ + T2 a a' σ ρ)) =
        (((if a = a' then (1 : ℂ) else 0) * chiralEdgeProjector hT a a) -
          ((‖chiralEdgeProjector hT a a'‖ ^ 2 : ℝ) : ℂ)) * ⟪γ, γ'⟫_ℂ := by
      have hterm (σ ρ : Fin 2) : T1 a' a ρ σ + T2 a a' σ ρ =
          (if σ = ρ then (2 : ℂ)⁻¹ * (((if a = a' then (1 : ℂ) else 0) *
            chiralEdgeProjector hT a a) - ((‖chiralEdgeProjector hT a a'‖ ^ 2 : ℝ) : ℂ)) else 0) *
            ⟪γ, γ'⟫_ℂ := by
        rw [hT1, hT2]; by_cases hσ : σ = ρ
        · subst hσ; simp only [ite_true]
          have hnorm : chiralEdgeProjector hT a a' * chiralEdgeProjector hT a' a =
              ((‖chiralEdgeProjector hT a a'‖ ^ 2 : ℝ) : ℂ) := by
            rw [← star_chiralEdgeProjector hT a a', Complex.star_def, Complex.mul_conj,
              Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
          by_cases ha : a = a'
          · subst ha; simp only [ite_true]; rw [← hnorm]; ring
          · simp only [ha, Ne.symm ha, ite_false]; rw [← hnorm]; ring
        · simp [hσ, Ne.symm hσ]
      simp_rw [hterm, ← Finset.sum_mul]; congr 1
      rw [Fin.sum_univ_two]
      simp only [Fin.sum_univ_two, Fin.isValue, ite_true, zero_ne_one, one_ne_zero, ite_false]
      ring
    have hdiag : (∑ a : A, ∑ a' : A, (V (Sum.inl a) (Sum.inl a') : ℂ) *
        ((if a = a' then (1 : ℂ) else 0) * chiralEdgeProjector hT a a)) =
        ∑ a : A, (V (Sum.inl a) (Sum.inl a) : ℂ) * chiralEdgeProjector hT a a := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_eq_single a]
      · simp
      · intro a' _ hne; simp [Ne.symm hne]
      · intro ha; exact (ha (Finset.mem_univ a)).elim
    have hsum_eq : ⟪gammaStateEmbed hT γ, (∑ a : A, ∑ a' : A,
        (V (Sum.inl a) (Sum.inl a') : ℂ) • ∑ σ : Fin 2, ∑ ρ : Fin 2,
          (edgeFieldCreate hT σ (Sum.inl a) ∘ₗ bulkFieldAnnih hT σ (Sum.inl a) ∘ₗ
            bulkFieldCreate hT ρ (Sum.inl a') ∘ₗ edgeFieldAnnih hT ρ (Sum.inl a') +
          bulkFieldCreate hT σ (Sum.inl a) ∘ₗ edgeFieldAnnih hT σ (Sum.inl a) ∘ₗ
            edgeFieldCreate hT ρ (Sum.inl a') ∘ₗ bulkFieldAnnih hT ρ (Sum.inl a')))
          (gammaStateEmbed hT γ')⟫_ℂ =
        ∑ a : A, ∑ a' : A, (V (Sum.inl a) (Sum.inl a') : ℂ) *
          ∑ σ : Fin 2, ∑ ρ : Fin 2, (T1 a a' σ ρ + T2 a a' σ ρ) := by
      rw [LinearMap.sum_apply, inner_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [LinearMap.sum_apply, inner_sum]
      refine Finset.sum_congr rfl fun a' _ ↦ ?_
      rw [LinearMap.smul_apply, inner_smul_right]; congr 1
      rw [LinearMap.sum_apply, inner_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [LinearMap.sum_apply, inner_sum]
      refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      rw [LinearMap.add_apply, inner_add_right]
    have hdist : (∑ a : A, ∑ a' : A, (V (Sum.inl a) (Sum.inl a') : ℂ) *
        ∑ σ : Fin 2, ∑ ρ : Fin 2, (T1 a a' σ ρ + T2 a a' σ ρ)) =
        (∑ a : A, ∑ a' : A, (V (Sum.inl a) (Sum.inl a') : ℂ) *
          ∑ σ : Fin 2, ∑ ρ : Fin 2, T1 a a' σ ρ) +
        (∑ a : A, ∑ a' : A, (V (Sum.inl a) (Sum.inl a') : ℂ) *
          ∑ σ : Fin 2, ∑ ρ : Fin 2, T2 a a' σ ρ) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun a' _ ↦ ?_
      rw [← mul_add, ← Finset.sum_add_distrib]
      exact congrArg _ (Finset.sum_congr rfl fun σ _ ↦ Finset.sum_add_distrib (M := ℂ))
    have hrecomb : (∑ a : A, ∑ a' : A, (V (Sum.inl a) (Sum.inl a') : ℂ) *
          ∑ σ : Fin 2, ∑ ρ : Fin 2, T1 a' a ρ σ) +
        (∑ a : A, ∑ a' : A, (V (Sum.inl a) (Sum.inl a') : ℂ) *
          ∑ σ : Fin 2, ∑ ρ : Fin 2, T2 a a' σ ρ) =
        ∑ a : A, ∑ a' : A, (V (Sum.inl a) (Sum.inl a') : ℂ) *
          ∑ σ : Fin 2, ∑ ρ : Fin 2, (T1 a' a ρ σ + T2 a a' σ ρ) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun a' _ ↦ ?_
      rw [← mul_add, ← Finset.sum_add_distrib]
      exact congrArg _ (Finset.sum_congr rfl fun σ _ ↦ (Finset.sum_add_distrib (M := ℂ)).symm)
    rw [hsum_eq, hdist, hswap, hrecomb]
    simp_rw [hcomb, ← mul_assoc, ← Finset.sum_mul, mul_sub, Finset.sum_sub_distrib, hdiag]
    ring
  rw [edgeBulkInteractionInner, LinearMap.add_apply, inner_add_right, LinearMap.smul_apply,
    inner_smul_right]
  dsimp only [edgeSiteNumOp, bulkSiteDensityOp] at hdir
  rw [hdir, hexch]

/-- Projector representation `(\ref{bb1})` of the bulk–bulk matrix element in the Dirac-sea
`\gamma`-subspace. -/
theorem bulkBulkInteractionInner_eq_proj (V : A ⊕ B → A ⊕ B → ℝ)
    (γ γ' : SpinFermionFock (ChiralEdgeIndex hT)) :
    bulkBulkInteractionInner hT V γ γ' =
      (2 : ℂ)⁻¹ * (∑ x : A ⊕ B, ∑ y : A ⊕ B, (V x y : ℂ) *
        ((2 * chiralBulkNegProjector hT x x - 1) * (2 * chiralBulkNegProjector hT y y - 1) +
          2 * chiralBulkPosProjector hT x y * chiralBulkNegProjector hT y x)) * ⟪γ, γ'⟫_ℂ := by
  rw [bulkBulkInteractionInner]
  simp_rw [inner_gammaStateEmbed_bulkDensity_mul, ← mul_assoc, ← Finset.sum_mul]
  ring

/-- Simplified bulk–bulk matrix element in the Dirac-sea `\gamma`-subspace. -/
theorem bulkBulkInteractionInner_eq {V : A ⊕ B → A ⊕ B → ℝ} (hV : ∀ x y, V x y = V y x)
    (γ γ' : SpinFermionFock (ChiralEdgeIndex hT)) :
    bulkBulkInteractionInner hT V γ γ' =
      ((2 : ℂ)⁻¹ * (∑ a : A, ∑ a' : A, (V (Sum.inl a) (Sum.inl a') : ℂ) *
          chiralEdgeProjector hT a a * chiralEdgeProjector hT a' a') -
        (2 : ℂ)⁻¹ * (∑ a : A, (V (Sum.inl a) (Sum.inl a) : ℂ) * chiralEdgeProjector hT a a) +
        (2 : ℂ)⁻¹ * (∑ a : A, ∑ a' : A, (V (Sum.inl a) (Sum.inl a') : ℂ) *
          ((‖chiralEdgeProjector hT a a'‖ ^ 2 : ℝ) : ℂ)) +
        (bulkEnergyShiftE1 hT V : ℂ)) * ⟪γ, γ'⟫_ℂ := by
  classical
  rw [bulkBulkInteractionInner_eq_proj]; congr 1
  simp_rw [mul_add, Finset.sum_add_distrib]
  have hdir : (2 : ℂ)⁻¹ * ∑ x : A ⊕ B, ∑ y : A ⊕ B, (V x y : ℂ) *
      ((2 * chiralBulkNegProjector hT x x - 1) * (2 * chiralBulkNegProjector hT y y - 1)) =
      (2 : ℂ)⁻¹ * ∑ a : A, ∑ a' : A, (V (Sum.inl a) (Sum.inl a') : ℂ) *
        chiralEdgeProjector hT a a * chiralEdgeProjector hT a' a' := by
    congr 1; rw [Fintype.sum_sum_type]
    have hb : (∑ b : B, ∑ y : A ⊕ B, (V (Sum.inr b) y : ℂ) *
        ((2 * chiralBulkNegProjector hT (Sum.inr b) (Sum.inr b) - 1) *
          (2 * chiralBulkNegProjector hT y y - 1))) = 0 :=
      Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun y _ ↦ by
        rw [chiralBulkNegProjector_inr_inr, chiralBulkPosProjector_inr_inr,
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; ring
    rw [hb, add_zero]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Fintype.sum_sum_type]
    have hb' : (∑ b' : B, (V (Sum.inl a) (Sum.inr b') : ℂ) *
        ((2 * chiralBulkNegProjector hT (Sum.inl a) (Sum.inl a) - 1) *
          (2 * chiralBulkNegProjector hT (Sum.inr b') (Sum.inr b') - 1))) = 0 :=
      Finset.sum_eq_zero fun b' _ ↦ by
        rw [chiralBulkNegProjector_inr_inr, chiralBulkPosProjector_inr_inr,
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; ring
    rw [hb', add_zero]; refine Finset.sum_congr rfl fun a' _ ↦ ?_
    rw [chiralBulkNegProjector_inl_inl, chiralBulkPosProjector_inl_inl,
      chiralBulkNegProjector_inl_inl, chiralBulkPosProjector_inl_inl,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    ring
  have hexch : (2 : ℂ)⁻¹ * ∑ x : A ⊕ B, ∑ y : A ⊕ B, (V x y : ℂ) *
      (2 * chiralBulkPosProjector hT x y * chiralBulkNegProjector hT y x) =
      -(2 : ℂ)⁻¹ * (∑ a : A, (V (Sum.inl a) (Sum.inl a) : ℂ) * chiralEdgeProjector hT a a) +
      (2 : ℂ)⁻¹ * (∑ a : A, ∑ a' : A, (V (Sum.inl a) (Sum.inl a') : ℂ) *
        ((‖chiralEdgeProjector hT a a'‖ ^ 2 : ℝ) : ℂ)) +
      (bulkEnergyShiftE1 hT V : ℂ) := by
    have h2 : (2 : ℂ)⁻¹ * ∑ x : A ⊕ B, ∑ y : A ⊕ B, (V x y : ℂ) *
        (2 * chiralBulkPosProjector hT x y * chiralBulkNegProjector hT y x) =
        ∑ x : A ⊕ B, ∑ y : A ⊕ B, (V x y : ℂ) *
          (chiralBulkPosProjector hT x y * chiralBulkNegProjector hT y x) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      ring
    rw [h2, Fintype.sum_sum_type]
    have hAA : (∑ a : A, ∑ y : A ⊕ B, (V (Sum.inl a) y : ℂ) *
        (chiralBulkPosProjector hT (Sum.inl a) y * chiralBulkNegProjector hT y (Sum.inl a))) =
        (∑ a : A, ∑ a' : A, (V (Sum.inl a) (Sum.inl a') : ℂ) *
          (chiralBulkPosProjector hT (Sum.inl a) (Sum.inl a') *
            chiralBulkNegProjector hT (Sum.inl a') (Sum.inl a))) +
        ∑ a : A, ∑ b : B, (V (Sum.inl a) (Sum.inr b) : ℂ) *
          (chiralBulkPosProjector hT (Sum.inl a) (Sum.inr b) *
            chiralBulkNegProjector hT (Sum.inr b) (Sum.inl a)) := by
      simp_rw [Fintype.sum_sum_type]; exact Finset.sum_add_distrib
    have hBB : (∑ b : B, ∑ y : A ⊕ B, (V (Sum.inr b) y : ℂ) *
        (chiralBulkPosProjector hT (Sum.inr b) y * chiralBulkNegProjector hT y (Sum.inr b))) =
        (∑ b : B, ∑ a : A, (V (Sum.inr b) (Sum.inl a) : ℂ) *
          (chiralBulkPosProjector hT (Sum.inr b) (Sum.inl a) *
            chiralBulkNegProjector hT (Sum.inl a) (Sum.inr b))) +
        ∑ b : B, ∑ b' : B, (V (Sum.inr b) (Sum.inr b') : ℂ) *
          (chiralBulkPosProjector hT (Sum.inr b) (Sum.inr b') *
            chiralBulkNegProjector hT (Sum.inr b') (Sum.inr b)) := by
      simp_rw [Fintype.sum_sum_type]; exact Finset.sum_add_distrib
    have hAA_eval : (∑ a : A, ∑ a' : A, (V (Sum.inl a) (Sum.inl a') : ℂ) *
        (chiralBulkPosProjector hT (Sum.inl a) (Sum.inl a') *
          chiralBulkNegProjector hT (Sum.inl a') (Sum.inl a))) =
        (4 : ℂ)⁻¹ * (∑ a : A, (V (Sum.inl a) (Sum.inl a) : ℂ)) -
        (2 : ℂ)⁻¹ * (∑ a : A, (V (Sum.inl a) (Sum.inl a) : ℂ) * chiralEdgeProjector hT a a) +
        (4 : ℂ)⁻¹ * (∑ a : A, ∑ a' : A, (V (Sum.inl a) (Sum.inl a') : ℂ) *
          ((‖chiralEdgeProjector hT a a'‖ ^ 2 : ℝ) : ℂ)) := by
      have hterm (a a' : A) :
          (V (Sum.inl a) (Sum.inl a') : ℂ) *
            (chiralBulkPosProjector hT (Sum.inl a) (Sum.inl a') *
              chiralBulkNegProjector hT (Sum.inl a') (Sum.inl a)) =
          (4 : ℂ)⁻¹ * ((V (Sum.inl a) (Sum.inl a') : ℂ) * (if a = a' then 1 else 0)) -
          (2 : ℂ)⁻¹ * ((V (Sum.inl a) (Sum.inl a') : ℂ) *
            ((if a = a' then 1 else 0) * chiralEdgeProjector hT a a)) +
          (4 : ℂ)⁻¹ * ((V (Sum.inl a) (Sum.inl a') : ℂ) *
            ((‖chiralEdgeProjector hT a a'‖ ^ 2 : ℝ) : ℂ)) := by
        rw [chiralBulkNegProjector_inl_inl, chiralBulkPosProjector_inl_inl,
          chiralBulkPosProjector_inl_inl]
        have hnorm : chiralEdgeProjector hT a a' * chiralEdgeProjector hT a' a =
            ((‖chiralEdgeProjector hT a a'‖ ^ 2 : ℝ) : ℂ) := by
          rw [← star_chiralEdgeProjector hT a a', Complex.star_def, Complex.mul_conj,
            Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
        by_cases ha : a = a'
        · subst ha; simp only [ite_true]; rw [← hnorm]; ring
        · simp only [ha, Ne.symm ha, ite_false]; rw [← hnorm]; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hd1 : (∑ a : A, ∑ a' : A, (V (Sum.inl a) (Sum.inl a') : ℂ) *
          (if a = a' then (1 : ℂ) else 0)) = ∑ a : A, (V (Sum.inl a) (Sum.inl a) : ℂ) := by
        refine Finset.sum_congr rfl fun a _ ↦ (Finset.sum_eq_single a ?_ ?_).trans (by simp)
        · intro a' _ hne; simp [Ne.symm hne]
        · intro ha; exact (ha (Finset.mem_univ a)).elim
      have hd2 : (∑ a : A, ∑ a' : A, (V (Sum.inl a) (Sum.inl a') : ℂ) *
          ((if a = a' then (1 : ℂ) else 0) * chiralEdgeProjector hT a a)) =
          ∑ a : A, (V (Sum.inl a) (Sum.inl a) : ℂ) * chiralEdgeProjector hT a a := by
        refine Finset.sum_congr rfl fun a _ ↦ (Finset.sum_eq_single a ?_ ?_).trans (by simp)
        · intro a' _ hne; simp [Ne.symm hne]
        · intro ha; exact (ha (Finset.mem_univ a)).elim
      rw [hd1, hd2]
    have hBB_eval : (∑ b : B, ∑ b' : B, (V (Sum.inr b) (Sum.inr b') : ℂ) *
        (chiralBulkPosProjector hT (Sum.inr b) (Sum.inr b') *
          chiralBulkNegProjector hT (Sum.inr b') (Sum.inr b))) =
        (4 : ℂ)⁻¹ * (∑ b : B, (V (Sum.inr b) (Sum.inr b) : ℂ)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.sum_eq_single b]
      · rw [chiralBulkNegProjector_inr_inr, chiralBulkPosProjector_inr_inr,
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; ring
      · intro b' _ hne
        rw [chiralBulkNegProjector_inr_inr, chiralBulkPosProjector_inr_inr,
          ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne]; ring
      · intro hb; exact (hb (Finset.mem_univ b)).elim
    have hAB_eval : (∑ a : A, ∑ b : B, (V (Sum.inl a) (Sum.inr b) : ℂ) *
        (chiralBulkPosProjector hT (Sum.inl a) (Sum.inr b) *
          chiralBulkNegProjector hT (Sum.inr b) (Sum.inl a))) +
        (∑ b : B, ∑ a : A, (V (Sum.inr b) (Sum.inl a) : ℂ) *
          (chiralBulkPosProjector hT (Sum.inr b) (Sum.inl a) *
            chiralBulkNegProjector hT (Sum.inl a) (Sum.inr b))) =
        -2 * ∑ a : A, ∑ b : B, (V (Sum.inl a) (Sum.inr b) : ℂ) *
          ((‖chiralBulkPosProjector hT (Sum.inl a) (Sum.inr b)‖ ^ 2 : ℝ) : ℂ) := by
      have hba : (∑ b : B, ∑ a : A, (V (Sum.inr b) (Sum.inl a) : ℂ) *
          (chiralBulkPosProjector hT (Sum.inr b) (Sum.inl a) *
            chiralBulkNegProjector hT (Sum.inl a) (Sum.inr b))) =
          ∑ a : A, ∑ b : B, (V (Sum.inl a) (Sum.inr b) : ℂ) *
            (chiralBulkPosProjector hT (Sum.inl a) (Sum.inr b) *
              chiralBulkNegProjector hT (Sum.inr b) (Sum.inl a)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        rw [hV (Sum.inr b) (Sum.inl a), chiralBulkNegProjector_inl_inr,
          chiralBulkNegProjector_inr_inl]; ring
      rw [hba, ← two_mul, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [chiralBulkNegProjector_inr_inl, ← star_chiralBulkPosProjector hT (Sum.inl a) (Sum.inr b),
        mul_neg, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow]; ring
    have hdiagX : (4 : ℂ)⁻¹ * (∑ a : A, (V (Sum.inl a) (Sum.inl a) : ℂ)) +
        (4 : ℂ)⁻¹ * (∑ b : B, (V (Sum.inr b) (Sum.inr b) : ℂ)) =
        (4 : ℂ)⁻¹ * ∑ x : A ⊕ B, (V x x : ℂ) := by
      rw [← mul_add, Fintype.sum_sum_type]
    rw [hAA, hBB]
    calc (∑ a : A, ∑ a' : A, (V (Sum.inl a) (Sum.inl a') : ℂ) *
            (chiralBulkPosProjector hT (Sum.inl a) (Sum.inl a') *
              chiralBulkNegProjector hT (Sum.inl a') (Sum.inl a))) +
          (∑ a : A, ∑ b : B, (V (Sum.inl a) (Sum.inr b) : ℂ) *
            (chiralBulkPosProjector hT (Sum.inl a) (Sum.inr b) *
              chiralBulkNegProjector hT (Sum.inr b) (Sum.inl a))) +
          ((∑ b : B, ∑ a : A, (V (Sum.inr b) (Sum.inl a) : ℂ) *
            (chiralBulkPosProjector hT (Sum.inr b) (Sum.inl a) *
              chiralBulkNegProjector hT (Sum.inl a) (Sum.inr b))) +
          ∑ b : B, ∑ b' : B, (V (Sum.inr b) (Sum.inr b') : ℂ) *
            (chiralBulkPosProjector hT (Sum.inr b) (Sum.inr b') *
              chiralBulkNegProjector hT (Sum.inr b') (Sum.inr b)))
      _ = (∑ a : A, ∑ a' : A, (V (Sum.inl a) (Sum.inl a') : ℂ) *
            (chiralBulkPosProjector hT (Sum.inl a) (Sum.inl a') *
              chiralBulkNegProjector hT (Sum.inl a') (Sum.inl a))) +
          (∑ b : B, ∑ b' : B, (V (Sum.inr b) (Sum.inr b') : ℂ) *
            (chiralBulkPosProjector hT (Sum.inr b) (Sum.inr b') *
              chiralBulkNegProjector hT (Sum.inr b') (Sum.inr b))) +
          ((∑ a : A, ∑ b : B, (V (Sum.inl a) (Sum.inr b) : ℂ) *
            (chiralBulkPosProjector hT (Sum.inl a) (Sum.inr b) *
              chiralBulkNegProjector hT (Sum.inr b) (Sum.inl a))) +
          ∑ b : B, ∑ a : A, (V (Sum.inr b) (Sum.inl a) : ℂ) *
            (chiralBulkPosProjector hT (Sum.inr b) (Sum.inl a) *
              chiralBulkNegProjector hT (Sum.inl a) (Sum.inr b))) := by ring
      _ = _ := by
        rw [hAA_eval, hBB_eval, hAB_eval, bulkEnergyShiftE1_def]
        push_cast
        have h4 : (1 / 4 : ℂ) = (4 : ℂ)⁻¹ := by norm_num
        rw [h4, ← hdiagX]
        ring
  rw [mul_add, hdir, hexch]; ring

/-- Exact first-order matrix element of `fockInteractionHam V` in the Dirac-sea `\gamma`-subspace:
`\langle \gamma | H_{\mathrm{int}} | \gamma' \rangle =
\langle \gamma | h_{\mathrm{int}} | \gamma' \rangle + E^{(1)} \langle \gamma | \gamma' \rangle`. -/
theorem fockInteractionHam_gamma_inner {V : A ⊕ B → A ⊕ B → ℝ} (hV : ∀ x y, V x y = V y x)
    (γ γ' : SpinFermionFock (ChiralEdgeIndex hT)) :
    ⟪gammaStateEmbed hT γ, fockInteractionHam V (gammaStateEmbed hT γ')⟫_ℂ =
      ⟪γ, projectedEdgeInteractionHam hT V γ'⟫_ℂ +
        (bulkEnergyShiftE1 hT V : ℂ) * ⟪γ, γ'⟫_ℂ := by
  have hproj_exp : ⟪γ, projectedEdgeInteractionHam hT V γ'⟫_ℂ =
      edgeEdgeInteractionInner hT V γ γ' +
      (-∑ a : A, ∑ a' : A, (V (Sum.inl a) (Sum.inl a') : ℂ) * chiralEdgeProjector hT a' a' *
        ∑ σ : Fin 2, ⟪gammaStateEmbed hT γ,
          (edgeFieldCreate hT σ (Sum.inl a) ∘ₗ edgeFieldAnnih hT σ (Sum.inl a))
            (gammaStateEmbed hT γ')⟫_ℂ) +
      (2 : ℂ)⁻¹ * (∑ a : A, ∑ a' : A, (V (Sum.inl a) (Sum.inl a') : ℂ) *
        chiralEdgeProjector hT a a * chiralEdgeProjector hT a' a') * ⟪γ, γ'⟫_ℂ := by
    rw [inner_projectedEdgeInteractionHam]
    have hpair (a a' : A) :
        ⟪chiralEdgeSiteDensity hT a γ, chiralEdgeSiteDensity hT a' γ'⟫_ℂ =
        (∑ σ : Fin 2, ∑ ρ : Fin 2,
          ⟪gammaStateEmbed hT γ,
            (edgeFieldCreate hT σ (Sum.inl a) ∘ₗ edgeFieldAnnih hT σ (Sum.inl a) ∘ₗ
              edgeFieldCreate hT ρ (Sum.inl a') ∘ₗ edgeFieldAnnih hT ρ (Sum.inl a'))
              (gammaStateEmbed hT γ')⟫_ℂ) -
        chiralEdgeProjector hT a' a' * ∑ σ : Fin 2, ⟪gammaStateEmbed hT γ,
          (edgeFieldCreate hT σ (Sum.inl a) ∘ₗ edgeFieldAnnih hT σ (Sum.inl a))
            (gammaStateEmbed hT γ')⟫_ℂ -
        chiralEdgeProjector hT a a * ∑ ρ : Fin 2, ⟪gammaStateEmbed hT γ,
          (edgeFieldCreate hT ρ (Sum.inl a') ∘ₗ edgeFieldAnnih hT ρ (Sum.inl a'))
            (gammaStateEmbed hT γ')⟫_ℂ +
        chiralEdgeProjector hT a a * chiralEdgeProjector hT a' a' * ⟪γ, γ'⟫_ℂ := by
      have h1 : ⟪chiralEdgeSiteDensity hT a γ, chiralEdgeSiteDensity hT a' γ'⟫_ℂ =
          ⟪γ, chiralEdgeSiteDensity hT a (chiralEdgeSiteDensity hT a' γ')⟫_ℂ := by
        rw [← LinearMap.adjoint_inner_right, adjoint_chiralEdgeSiteDensity]
      rw [h1, chiralEdgeSiteDensity_apply hT a' γ', map_sub, map_smul, map_sum,
        inner_sub_right, inner_sum, inner_smul_right]
      simp_rw [chiralEdgeSiteDensity_apply, inner_sub_right, inner_sum, inner_smul_right,
        Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hquad : (∑ σ : Fin 2, ∑ ρ : Fin 2, ⟪γ, chiralEdgeFieldCreate hT ρ a
          (chiralEdgeFieldAnnih hT ρ a
            (chiralEdgeFieldCreate hT σ a' (chiralEdgeFieldAnnih hT σ a' γ')))⟫_ℂ) =
          ∑ σ : Fin 2, ∑ ρ : Fin 2, ⟪gammaStateEmbed hT γ,
            (edgeFieldCreate hT σ (Sum.inl a) ∘ₗ edgeFieldAnnih hT σ (Sum.inl a) ∘ₗ
              edgeFieldCreate hT ρ (Sum.inl a') ∘ₗ edgeFieldAnnih hT ρ (Sum.inl a'))
              (gammaStateEmbed hT γ')⟫_ℂ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun ρ _ ↦ ?_
        simp only [LinearMap.comp_apply, edgeFieldAnnih_inl_gammaStateEmbed,
          edgeFieldCreate_inl_gammaStateEmbed, (gammaStateEmbed hT).inner_map_map]
      have hleft (b : A) (τ : Fin 2) :
          ⟪γ, chiralEdgeFieldCreate hT τ b (chiralEdgeFieldAnnih hT τ b γ')⟫_ℂ =
          ⟪gammaStateEmbed hT γ,
            (edgeFieldCreate hT τ (Sum.inl b) ∘ₗ edgeFieldAnnih hT τ (Sum.inl b))
              (gammaStateEmbed hT γ')⟫_ℂ := by
        simp only [LinearMap.comp_apply, edgeFieldAnnih_inl_gammaStateEmbed,
          edgeFieldCreate_inl_gammaStateEmbed, (gammaStateEmbed hT).inner_map_map]
      rw [hquad]
      simp_rw [hleft]
      ring
    simp_rw [hpair, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hsym : (∑ a : A, ∑ a' : A, (V (Sum.inl a) (Sum.inl a') : ℂ) *
        (chiralEdgeProjector hT a a * ∑ ρ : Fin 2, ⟪gammaStateEmbed hT γ,
          (edgeFieldCreate hT ρ (Sum.inl a') ∘ₗ edgeFieldAnnih hT ρ (Sum.inl a'))
            (gammaStateEmbed hT γ')⟫_ℂ)) =
        ∑ a : A, ∑ a' : A, (V (Sum.inl a) (Sum.inl a') : ℂ) *
          (chiralEdgeProjector hT a' a' * ∑ σ : Fin 2, ⟪gammaStateEmbed hT γ,
            (edgeFieldCreate hT σ (Sum.inl a) ∘ₗ edgeFieldAnnih hT σ (Sum.inl a))
              (gammaStateEmbed hT γ')⟫_ℂ) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a' _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
      rw [hV (Sum.inl a') (Sum.inl a)]
    rw [hsym, edgeEdgeInteractionInner]
    have hlast : (∑ a : A, ∑ a' : A, (V (Sum.inl a) (Sum.inl a') : ℂ) *
        (chiralEdgeProjector hT a a * chiralEdgeProjector hT a' a' * ⟪γ, γ'⟫_ℂ)) =
        (∑ a : A, ∑ a' : A, (V (Sum.inl a) (Sum.inl a') : ℂ) *
          chiralEdgeProjector hT a a * chiralEdgeProjector hT a' a') * ⟪γ, γ'⟫_ℂ := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a' _ ↦ by ring
    rw [hlast]
    have hmid : (∑ a : A, ∑ a' : A, (V (Sum.inl a) (Sum.inl a') : ℂ) *
        (chiralEdgeProjector hT a' a' * ∑ σ : Fin 2, ⟪gammaStateEmbed hT γ,
          (edgeFieldCreate hT σ (Sum.inl a) ∘ₗ edgeFieldAnnih hT σ (Sum.inl a))
            (gammaStateEmbed hT γ')⟫_ℂ)) =
        ∑ a : A, ∑ a' : A, (V (Sum.inl a) (Sum.inl a') : ℂ) * chiralEdgeProjector hT a' a' *
          ∑ σ : Fin 2, ⟪gammaStateEmbed hT γ,
            (edgeFieldCreate hT σ (Sum.inl a) ∘ₗ edgeFieldAnnih hT σ (Sum.inl a))
              (gammaStateEmbed hT γ')⟫_ℂ := by
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun a' _ ↦ by ring
    rw [hmid]; ring
  rw [fockInteractionHam_gamma_inner_eq_sum hT hV, edgeBulkInteractionInner_eq hT hV,
    bulkBulkInteractionInner_eq hT hV, hproj_exp]
  ring

/-- **First-order Rayleigh–Schrödinger degenerate perturbation theorem (`\ref{curlyH}`,
`\ref{int3}`)**: in the Dirac-sea `\gamma`-subspace, the total interacting Hamiltonian
`totalTightBindingHam T V` has exact matrix elements
$$\langle \gamma | H_0 + H_{\mathrm{int}} | \gamma' \rangle =
\langle \gamma | h_{\mathrm{int}} | \gamma' \rangle + (E_0 + E^{(1)}) \langle \gamma | \gamma'
\rangle.$$ -/
theorem totalTightBindingHam_gamma_inner {V : A ⊕ B → A ⊕ B → ℝ} (hV : ∀ x y, V x y = V y x)
    (γ γ' : SpinFermionFock (ChiralEdgeIndex hT)) :
    ⟪gammaStateEmbed hT γ, totalTightBindingHam T V (gammaStateEmbed hT γ')⟫_ℂ =
      ⟪γ, projectedEdgeInteractionHam hT V γ'⟫_ℂ +
        ((vacuumEnergyE0 hT + bulkEnergyShiftE1 hT V : ℝ) : ℂ) * ⟪γ, γ'⟫_ℂ := by
  rw [totalTightBindingHam_apply, inner_add_right, bipartiteTightBindingHam_gamma_inner hT,
    fockInteractionHam_gamma_inner hT hV, Complex.ofReal_add]
  ring

end PerturbationReduction

/-! ### 2. Positivity of $h_{\mathrm{int}}$, Singlet Ground State, and Ribbon Specialization -/

section KernelRestriction

private lemma isPositiveInteractionKernel_inl {A B : Type*} [Finite A] [Finite B]
    (V : A ⊕ B → A ⊕ B → ℝ) [hV : IsPositiveInteractionKernel V] :
    IsPositiveInteractionKernel (fun a a' : A ↦ V (Sum.inl a) (Sum.inl a')) := by
  rw [isPositiveInteractionKernel_iff_posDef] at hV ⊢
  exact hV.submatrix Sum.inl_injective

end KernelRestriction

section PositivityAndRibbon

variable {A B : Type*} [Fintype A] [Fintype B] {T : Matrix B A ℂ}
variable (hT : Function.Injective T.conjTranspose.mulVecLin)

/-- For any positive two-body interaction kernel `V`, `projectedEdgeInteractionHam hT V` is
positive semi-definite on `SpinFermionFock (ChiralEdgeIndex hT)`. -/
theorem inner_projectedEdgeInteractionHam_self_re_nonneg (V : A ⊕ B → A ⊕ B → ℝ)
    [hV : IsPositiveInteractionKernel V] (γ : SpinFermionFock (ChiralEdgeIndex hT)) :
    0 ≤ (⟪γ, projectedEdgeInteractionHam hT V γ⟫_ℂ).re := by
  classical
  have hVA : IsPositiveInteractionKernel (fun a a' : A ↦ V (Sum.inl a) (Sum.inl a')) :=
    isPositiveInteractionKernel_inl V
  let b := stdOrthonormalBasis ℂ (SpinFermionFock (ChiralEdgeIndex hT))
  rw [inner_projectedEdgeInteractionHam,
    show ((2 : ℂ)⁻¹ : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
  refine mul_nonneg (by positivity) ?_
  have hexp : (∑ a : A, ∑ a' : A, (V (Sum.inl a) (Sum.inl a') : ℂ) *
      ⟪chiralEdgeSiteDensity hT a γ, chiralEdgeSiteDensity hT a' γ⟫_ℂ).re =
      ∑ g, ∑ a : A, ∑ a' : A,
        (star ⟪b g, chiralEdgeSiteDensity hT a γ⟫_ℂ * (V (Sum.inl a) (Sum.inl a') : ℂ) *
          ⟪b g, chiralEdgeSiteDensity hT a' γ⟫_ℂ).re := by
    rw [Complex.re_sum]
    have h1 : (∑ a : A, (∑ a' : A, (V (Sum.inl a) (Sum.inl a') : ℂ) *
        ⟪chiralEdgeSiteDensity hT a γ, chiralEdgeSiteDensity hT a' γ⟫_ℂ).re) =
        ∑ a : A, ∑ a' : A, ∑ g, (star ⟪b g, chiralEdgeSiteDensity hT a γ⟫_ℂ *
          (V (Sum.inl a) (Sum.inl a') : ℂ) * ⟪b g, chiralEdgeSiteDensity hT a' γ⟫_ℂ).re := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Complex.re_sum]; refine Finset.sum_congr rfl fun a' _ ↦ ?_
      rw [← b.sum_inner_mul_inner (chiralEdgeSiteDensity hT a γ) (chiralEdgeSiteDensity hT a' γ),
        Finset.mul_sum, Complex.re_sum]
      exact Finset.sum_congr rfl fun g _ ↦ congrArg Complex.re
        (by rw [RCLike.star_def, inner_conj_symm]; ring)
    have h2 : (∑ a : A, ∑ a' : A, ∑ g, (star ⟪b g, chiralEdgeSiteDensity hT a γ⟫_ℂ *
        (V (Sum.inl a) (Sum.inl a') : ℂ) * ⟪b g, chiralEdgeSiteDensity hT a' γ⟫_ℂ).re) =
        ∑ a : A, ∑ g, ∑ a' : A, (star ⟪b g, chiralEdgeSiteDensity hT a γ⟫_ℂ *
          (V (Sum.inl a) (Sum.inl a') : ℂ) * ⟪b g, chiralEdgeSiteDensity hT a' γ⟫_ℂ).re :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [h1, h2]; exact Finset.sum_comm
  rw [hexp]; refine Finset.sum_nonneg fun g _ ↦ ?_
  simpa only [tsum_fintype] using
    hVA.quad_nonneg (fun a : A ↦ ⟪b g, chiralEdgeSiteDensity hT a γ⟫_ℂ)
      (hasSum_fintype _).summable

/-- Ground-state kernel characterization of `projectedEdgeInteractionHam hT V` for any positive
two-body interaction kernel `V`: `h_int γ = 0 ↔ ∀ a : A, ρ^{(0)}(a) γ = 0`. -/
theorem projectedEdgeInteractionHam_eq_zero_iff (V : A ⊕ B → A ⊕ B → ℝ)
    [hV : IsPositiveInteractionKernel V] (γ : SpinFermionFock (ChiralEdgeIndex hT)) :
    projectedEdgeInteractionHam hT V γ = 0 ↔ ∀ a : A, chiralEdgeSiteDensity hT a γ = 0 := by
  classical
  have hVA : IsPositiveInteractionKernel (fun a a' : A ↦ V (Sum.inl a) (Sum.inl a')) :=
    isPositiveInteractionKernel_inl V
  refine ⟨fun h0 a ↦ ?_, fun hall ↦ ?_⟩
  · have hre : (⟪γ, projectedEdgeInteractionHam hT V γ⟫_ℂ).re = 0 := by
      rw [h0, inner_zero_right, Complex.zero_re]
    let b := stdOrthonormalBasis ℂ (SpinFermionFock (ChiralEdgeIndex hT))
    rw [inner_projectedEdgeInteractionHam,
      show ((2 : ℂ)⁻¹ : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul, mul_eq_zero]
      at hre
    have hexp : (∑ a : A, ∑ a' : A, (V (Sum.inl a) (Sum.inl a') : ℂ) *
        ⟪chiralEdgeSiteDensity hT a γ, chiralEdgeSiteDensity hT a' γ⟫_ℂ).re =
        ∑ g, ∑ a : A, ∑ a' : A,
          (star ⟪b g, chiralEdgeSiteDensity hT a γ⟫_ℂ * (V (Sum.inl a) (Sum.inl a') : ℂ) *
            ⟪b g, chiralEdgeSiteDensity hT a' γ⟫_ℂ).re := by
      rw [Complex.re_sum]
      have h1 : (∑ a : A, (∑ a' : A, (V (Sum.inl a) (Sum.inl a') : ℂ) *
          ⟪chiralEdgeSiteDensity hT a γ, chiralEdgeSiteDensity hT a' γ⟫_ℂ).re) =
          ∑ a : A, ∑ a' : A, ∑ g, (star ⟪b g, chiralEdgeSiteDensity hT a γ⟫_ℂ *
            (V (Sum.inl a) (Sum.inl a') : ℂ) * ⟪b g, chiralEdgeSiteDensity hT a' γ⟫_ℂ).re := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Complex.re_sum]; refine Finset.sum_congr rfl fun a' _ ↦ ?_
        rw [← b.sum_inner_mul_inner (chiralEdgeSiteDensity hT a γ) (chiralEdgeSiteDensity hT a' γ),
          Finset.mul_sum, Complex.re_sum]
        exact Finset.sum_congr rfl fun g _ ↦ congrArg Complex.re
          (by rw [RCLike.star_def, inner_conj_symm]; ring)
      have h2 : (∑ a : A, ∑ a' : A, ∑ g, (star ⟪b g, chiralEdgeSiteDensity hT a γ⟫_ℂ *
          (V (Sum.inl a) (Sum.inl a') : ℂ) * ⟪b g, chiralEdgeSiteDensity hT a' γ⟫_ℂ).re) =
          ∑ a : A, ∑ g, ∑ a' : A, (star ⟪b g, chiralEdgeSiteDensity hT a γ⟫_ℂ *
            (V (Sum.inl a) (Sum.inl a') : ℂ) * ⟪b g, chiralEdgeSiteDensity hT a' γ⟫_ℂ).re :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      rw [h1, h2]; exact Finset.sum_comm
    rw [hexp] at hre
    have hall_g := (Finset.sum_eq_zero_iff_of_nonneg fun g _ ↦ by
      simpa only [tsum_fintype] using
        hVA.quad_nonneg (fun a : A ↦ ⟪b g, chiralEdgeSiteDensity hT a γ⟫_ℂ)
          (hasSum_fintype _).summable).mp (hre.resolve_left (by norm_num))
    rw [← b.sum_repr' (chiralEdgeSiteDensity hT a γ)]
    refine Finset.sum_eq_zero fun g _ ↦ ?_
    have hg0 := hVA.eq_zero_of_quad_eq_zero
      (fun a' : A ↦ ⟪b g, chiralEdgeSiteDensity hT a' γ⟫_ℂ) (hasSum_fintype _).summable
      (by simpa only [tsum_fintype] using hall_g g (Finset.mem_univ g)) a
    rw [hg0, zero_smul]
  · rw [projectedEdgeInteractionHam_def, LinearMap.smul_apply, LinearMap.sum_apply]
    refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun a _ ↦ ?_)
    rw [LinearMap.sum_apply]; refine Finset.sum_eq_zero fun a' _ ↦ ?_
    rw [LinearMap.smul_apply, LinearMap.comp_apply, hall a', map_zero, smul_zero]

/-- Every half-filled `𝔰𝔲(N)`-singlet state in `SpinFermionFock (ChiralEdgeIndex hT)` lies in
`LinearMap.ker (projectedEdgeInteractionHam hT V)`. -/
theorem suNSingletSubspace_le_ker_projectedEdgeInteractionHam (V : A ⊕ B → A ⊕ B → ℝ)
    [IsPositiveInteractionKernel V] :
    suNSingletSubspace (ChiralEdgeIndex hT) ≤ LinearMap.ker (projectedEdgeInteractionHam hT V) :=
  fun _ hγ ↦ LinearMap.mem_ker.mpr ((projectedEdgeInteractionHam_eq_zero_iff hT V _).mpr
    (chiralEdgeSiteDensity_eq_zero_of_mem_suNSingletSubspace hT hγ))

/-- In the Dirac-sea `\gamma`-subspace, any half-filled `𝔰𝔲(N)`-singlet state `γ'` achieves the
exact minimum first-order energy `E_0 + E^{(1)}`. -/
theorem totalTightBindingHam_gamma_inner_eq_of_mem_suNSingletSubspace {V : A ⊕ B → A ⊕ B → ℝ}
    [hV : IsPositiveInteractionKernel V] (γ : SpinFermionFock (ChiralEdgeIndex hT))
    {γ' : SpinFermionFock (ChiralEdgeIndex hT)}
    (hγ' : γ' ∈ suNSingletSubspace (ChiralEdgeIndex hT)) :
    ⟪gammaStateEmbed hT γ, totalTightBindingHam T V (gammaStateEmbed hT γ')⟫_ℂ =
      ((vacuumEnergyE0 hT + bulkEnergyShiftE1 hT V : ℝ) : ℂ) * ⟪γ, γ'⟫_ℂ := by
  have hk : projectedEdgeInteractionHam hT V γ' = 0 :=
    LinearMap.mem_ker.mp (suNSingletSubspace_le_ker_projectedEdgeInteractionHam hT V hγ')
  rw [totalTightBindingHam_gamma_inner hT hV.symm γ γ', hk, inner_zero_right, zero_add]

/-- Specialization of the first-order degenerate perturbation reduction to the finite `L × W`
zigzag-bearded graphene cylinder `zigzagRibbonTotalHam L W t V`. -/
theorem zigzagRibbonTotalHam_gamma_inner (L W : ℕ) [NeZero L] {t : ℂ} (ht : t ≠ 0)
    {V : ZigzagRibbonA L W ⊕ ZigzagRibbonB L W → ZigzagRibbonA L W ⊕ ZigzagRibbonB L W → ℝ}
    (hV : ∀ x y, V x y = V y x)
    (γ γ' : SpinFermionFock
      (ChiralEdgeIndex (zigzagRibbonHopping_conjTranspose_mulVecLin_injective L W ht))) :
    let hT := zigzagRibbonHopping_conjTranspose_mulVecLin_injective L W ht
    ⟪gammaStateEmbed hT γ, zigzagRibbonTotalHam L W t V (gammaStateEmbed hT γ')⟫_ℂ =
      ⟪γ, projectedEdgeInteractionHam hT V γ'⟫_ℂ +
        ((vacuumEnergyE0 hT + bulkEnergyShiftE1 hT V : ℝ) : ℂ) * ⟪γ, γ'⟫_ℂ := by
  rw [zigzagRibbonTotalHam_def]
  exact totalTightBindingHam_gamma_inner
    (zigzagRibbonHopping_conjTranspose_mulVecLin_injective L W ht) hV γ γ'

/-- **Erratum 4c disproof (`(\ref{bb})`, lines 427–429)**: For `V = 0` on
`zigzagRibbonHopping 5 1 1`, `fockInteractionHam 0` vanishes identically on `gammaStateEmbed`
whereas `vacuumEnergyE0` is strictly negative, refuting the extraneous
`+ E_0 \delta_{\gamma,\gamma'}` term in
`\langle \gamma | H_{\mathrm{int}} | \gamma' \rangle_{\mathrm{bulk-bulk}}`. -/
theorem fockInteractionHam_zero_gamma_inner_ne_vacuumEnergyE0 :
    let hT := zigzagRibbonHopping_conjTranspose_mulVecLin_injective 5 1 (one_ne_zero : (1 : ℂ) ≠ 0)
    ⟪gammaStateEmbed hT fermionVacuum,
        fockInteractionHam (0 : ZigzagRibbonA 5 1 ⊕ ZigzagRibbonB 5 1 →
          ZigzagRibbonA 5 1 ⊕ ZigzagRibbonB 5 1 → ℝ) (gammaStateEmbed hT fermionVacuum)⟫_ℂ ≠
      (vacuumEnergyE0 hT : ℂ) *
        ⟪(fermionVacuum : SpinFermionFock (ChiralEdgeIndex hT)), fermionVacuum⟫_ℂ := by
  intro hT
  have hzero : fockInteractionHam (0 : ZigzagRibbonA 5 1 ⊕ ZigzagRibbonB 5 1 →
      ZigzagRibbonA 5 1 ⊕ ZigzagRibbonB 5 1 → ℝ) = 0 := by
    rw [fockInteractionHam_def]; simp
  rw [hzero, LinearMap.zero_apply, inner_zero_right]
  have hv1 : ⟪(fermionVacuum : SpinFermionFock (ChiralEdgeIndex hT)), fermionVacuum⟫_ℂ = 1 :=
    inner_fermionVacuum_self
  rw [hv1, mul_one]
  intro h
  have hre := congrArg Complex.re h
  rw [Complex.zero_re, Complex.ofReal_re, vacuumEnergyE0_eq_neg_two_sum] at hre
  have hpos : 0 < ∑ k : ZigzagRibbonB 5 1, chiralBulkFreq hT k :=
    Finset.sum_pos (fun k _ ↦ chiralBulkFreq_pos hT k) ⟨(0, ⟨0, by decide⟩), Finset.mem_univ _⟩
  linarith

end PositivityAndRibbon

end Papers.arxiv_2211_09282
