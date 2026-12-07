module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Ben Geloun, Sanjaye Ramgoolam,
   "Kronecker coefficients from algebras of bi-partite ribbon graphs", arXiv:2211.02544 (v2),
   https://arxiv.org/abs/2211.02544, DOI: https://doi.org/10.1140/epjs/s11734-023-00850-4.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_02544.CenterGeneration
public import Papers.arxiv_2211_02544.CenterOperators
public import Papers.arxiv_2211_02544.ClebschGordan
public import Papers.arxiv_2211_02544.RealSpecht
public import Papers.arxiv_2211_02544.RibbonAlgebra
public import Papers.arxiv_2211_02544.RibbonCounting
public import Mathlib.Data.Matrix.Basis

import Mathlib.Algebra.Algebra.Equiv
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Trace

/-!
# Fourier Basis, Wedderburn–Artin Decomposition, and Center Generation of $\mathcal{K}(n)$

This module formalizes the representation-theoretic Fourier basis
$Q^{R_1, R_2, R_3}_{\tau_1, \tau_2}$ of the bi-partite ribbon graph algebra $\mathcal{K}(n)$
(`arXiv:2211.02544v2`, Section 3.2–3.3), establishing:

* matrix-unit multiplication, inner-product orthogonality, and action of the inversion $S$;
* the Wedderburn–Artin isomorphism
  $\mathcal{K}(n) \cong \bigoplus_{R_1, R_2, R_3 \vdash n} M_{g(R_1, R_2, R_3)}(\mathbb{C})$;
* Proposition 1 (`tOp_mul_fourierElem`, `tOpK_mul_fourierElemK`): the Fourier basis elements are
  simultaneous eigenvectors of the central reconnection operators $T_k^{(i)}$;
* central block idempotents and algebraic generation of the center $\mathcal{Z}(\mathcal{K}(n))$
  by $\{T_k^{(i)} : 2 \le k \le \widetilde{k}_*,\; i \in \{0, 1, 2\}\}$ for
  $k_*(n) \le \widetilde{k}_* \le n$ (`center_KAlgebra_eq_adjoin_tOp`).

## Main declarations

* `Papers.arxiv_2211_02544.kappaNorm`, `fourierCoeff`, `fourierElem`, `fourierElemK`:
  the Fourier basis elements in `PermTensorAlgebra n` and `KAlgebra n`.
* `fourierElem_mul`, `gInner_fourierElem`, `SInv_fourierElem`:
  matrix-unit algebra, orthogonality under `gInner`, and inversion $S$.
* `FourierIndex`, `fourierBasis`, `wedderburnArtinEquiv`:
  the Fourier basis and Wedderburn–Artin isomorphism for $\mathcal{K}(n)$.
* `sum_singleCycleClass_spechtMat`, `tOp_mul_fourierElem`, `tOpK_mul_fourierElemK`:
  single-cycle Schur lemma and Proposition 1.
* `centralBlockIdem`, `mem_center_KAlgebra_iff`, `center_KAlgebra_eq_adjoin_tOp`:
  central block idempotents and generation of $\mathcal{Z}(\mathcal{K}(n))$.
-/

public section

namespace Papers.arxiv_2211_02544

open scoped Matrix RibbonAlgebra TensorProduct
open TauCeti

noncomputable section

/-! ### 1. Fourier basis elements $Q^{R_1, R_2, R_3}_{\tau_1, \tau_2}$ -/

/-- Normalization factor $\kappa_{R_1, R_2} = \frac{d(R_1) d(R_2)}{(n!)^2}$ in `ℂ`. -/
def kappaNorm {n : ℕ} (R₁ R₂ : n.Partition) : ℂ :=
  ((spechtDim R₁ : ℂ) * (spechtDim R₂ : ℂ)) / ((n.factorial : ℂ) ^ 2)

theorem kappaNorm_def {n : ℕ} (R₁ R₂ : n.Partition) :
    kappaNorm R₁ R₂ = ((spechtDim R₁ : ℂ) * (spechtDim R₂ : ℂ)) / ((n.factorial : ℂ) ^ 2) := by
  rfl

/-- Real coefficient of $\sigma_1 \otimes \sigma_2$ in the Fourier basis element
$Q^{R_1, R_2, R_3}_{\tau_1, \tau_2}$. -/
def fourierCoeff {n : ℕ} (R₁ R₂ R₃ : n.Partition)
    (τ₁ τ₂ : Fin (TauCeti.spechtKroneckerCoeff R₁ R₂ R₃))
    (σ₁ σ₂ : Equiv.Perm (Fin n)) : ℝ :=
  ((spechtDim R₁ : ℝ) * (spechtDim R₂ : ℝ)) / ((n.factorial : ℝ) ^ 2) *
    ∑ i₁ : Fin (spechtDim R₁), ∑ i₂ : Fin (spechtDim R₂), ∑ i₃ : Fin (spechtDim R₃),
      ∑ j₁ : Fin (spechtDim R₁), ∑ j₂ : Fin (spechtDim R₂),
        cgCoeff R₁ R₂ R₃ τ₁ i₁ i₂ i₃ * cgCoeff R₁ R₂ R₃ τ₂ j₁ j₂ i₃ *
          spechtMat R₁ σ₁ i₁ j₁ * spechtMat R₂ σ₂ i₂ j₂

theorem fourierCoeff_def {n : ℕ} (R₁ R₂ R₃ : n.Partition)
    (τ₁ τ₂ : Fin (TauCeti.spechtKroneckerCoeff R₁ R₂ R₃))
    (σ₁ σ₂ : Equiv.Perm (Fin n)) :
    fourierCoeff R₁ R₂ R₃ τ₁ τ₂ σ₁ σ₂ =
      ((spechtDim R₁ : ℝ) * (spechtDim R₂ : ℝ)) / ((n.factorial : ℝ) ^ 2) *
        ∑ i₁ : Fin (spechtDim R₁), ∑ i₂ : Fin (spechtDim R₂), ∑ i₃ : Fin (spechtDim R₃),
          ∑ j₁ : Fin (spechtDim R₁), ∑ j₂ : Fin (spechtDim R₂),
            cgCoeff R₁ R₂ R₃ τ₁ i₁ i₂ i₃ * cgCoeff R₁ R₂ R₃ τ₂ j₁ j₂ i₃ *
              spechtMat R₁ σ₁ i₁ j₁ * spechtMat R₂ σ₂ i₂ j₂ := by
  rfl

/-- The Fourier basis element $Q^{R_1, R_2, R_3}_{\tau_1, \tau_2} \in \mathbb{C}(S_n) \otimes
\mathbb{C}(S_n)$ (equation `qbasis`). -/
def fourierElem {n : ℕ} (R₁ R₂ R₃ : n.Partition)
    (τ₁ τ₂ : Fin (TauCeti.spechtKroneckerCoeff R₁ R₂ R₃)) : PermTensorAlgebra n :=
  ∑ σ₁ : Equiv.Perm (Fin n), ∑ σ₂ : Equiv.Perm (Fin n),
    (fourierCoeff R₁ R₂ R₃ τ₁ τ₂ σ₁ σ₂ : ℂ) • permPairBasis n (σ₁, σ₂)

theorem fourierElem_def {n : ℕ} (R₁ R₂ R₃ : n.Partition)
    (τ₁ τ₂ : Fin (TauCeti.spechtKroneckerCoeff R₁ R₂ R₃)) :
    fourierElem R₁ R₂ R₃ τ₁ τ₂ =
      ∑ σ₁ : Equiv.Perm (Fin n), ∑ σ₂ : Equiv.Perm (Fin n),
        (fourierCoeff R₁ R₂ R₃ τ₁ τ₂ σ₁ σ₂ : ℂ) • permPairBasis n (σ₁, σ₂) := by
  rfl

@[simp]
theorem permPairBasis_repr_fourierElem {n : ℕ} (R₁ R₂ R₃ : n.Partition)
    (τ₁ τ₂ : Fin (TauCeti.spechtKroneckerCoeff R₁ R₂ R₃))
    (p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :
    (permPairBasis n).repr (fourierElem R₁ R₂ R₃ τ₁ τ₂) p =
      (fourierCoeff R₁ R₂ R₃ τ₁ τ₂ p.1 p.2 : ℂ) := by
  classical
  rw [fourierElem_def, map_sum]
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
    smul_eq_mul, Module.Basis.repr_self_apply]
  rw [Finset.sum_eq_single p.1]
  · rw [Finset.sum_eq_single p.2]
    · simp
    · intro σ₂ _ hσ₂; simp [Prod.ext_iff, hσ₂]
    · intro hnot; exact (hnot (Finset.mem_univ p.2)).elim
  · intro σ₁ _ hσ₁
    refine Finset.sum_eq_zero fun σ₂ _ ↦ ?_
    simp [Prod.ext_iff, hσ₁]
  · intro hnot; exact (hnot (Finset.mem_univ p.1)).elim

private lemma fourierCoeff_eq_sum_pairs {n : ℕ} (R₁ R₂ R₃ : n.Partition)
    (τ₁ τ₂ : Fin (TauCeti.spechtKroneckerCoeff R₁ R₂ R₃)) (σ₁ σ₂ : Equiv.Perm (Fin n)) :
    fourierCoeff R₁ R₂ R₃ τ₁ τ₂ σ₁ σ₂ =
      ((spechtDim R₁ : ℝ) * (spechtDim R₂ : ℝ)) / ((n.factorial : ℝ) ^ 2) *
        ∑ i₃ : Fin (spechtDim R₃),
          ∑ p : Fin (spechtDim R₁) × Fin (spechtDim R₂),
            ∑ q : Fin (spechtDim R₁) × Fin (spechtDim R₂),
              cgCoeff R₁ R₂ R₃ τ₁ p.1 p.2 i₃ * cgCoeff R₁ R₂ R₃ τ₂ q.1 q.2 i₃ *
                spechtMat R₁ σ₁ p.1 q.1 * spechtMat R₂ σ₂ p.2 q.2 := by
  rw [fourierCoeff_def]
  congr 1
  have h1 :
      (∑ i₁ : Fin (spechtDim R₁), ∑ i₂ : Fin (spechtDim R₂), ∑ i₃ : Fin (spechtDim R₃),
        ∑ j₁ : Fin (spechtDim R₁), ∑ j₂ : Fin (spechtDim R₂),
          cgCoeff R₁ R₂ R₃ τ₁ i₁ i₂ i₃ * cgCoeff R₁ R₂ R₃ τ₂ j₁ j₂ i₃ *
            spechtMat R₁ σ₁ i₁ j₁ * spechtMat R₂ σ₂ i₂ j₂) =
      ∑ i₃, ∑ i₁, ∑ i₂, ∑ j₁, ∑ j₂,
        cgCoeff R₁ R₂ R₃ τ₁ i₁ i₂ i₃ * cgCoeff R₁ R₂ R₃ τ₂ j₁ j₂ i₃ *
          spechtMat R₁ σ₁ i₁ j₁ * spechtMat R₂ σ₂ i₂ j₂ :=
    (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
  rw [h1]
  refine Finset.sum_congr rfl fun i₃ _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ ?_
  exact (Fintype.sum_prod_type fun q : Fin (spechtDim R₁) × Fin (spechtDim R₂) ↦
    cgCoeff R₁ R₂ R₃ τ₁ i₁ i₂ i₃ * cgCoeff R₁ R₂ R₃ τ₂ q.1 q.2 i₃ *
      spechtMat R₁ σ₁ i₁ q.1 * spechtMat R₂ σ₂ i₂ q.2).symm

private lemma sum_swap_four {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → ℝ) :
    (∑ a : α, ∑ b : β, ∑ c : γ, ∑ d : δ, f a b c d) =
      ∑ c : γ, ∑ d : δ, ∑ a : α, ∑ b : β, f a b c d :=
  calc (∑ a : α, ∑ b : β, ∑ c : γ, ∑ d : δ, f a b c d)
      = ∑ a, ∑ c, ∑ b, ∑ d, f a b c d := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ a, ∑ c, ∑ d, ∑ b, f a b c d :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, f a b c d := Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma spechtMat_conj {n : ℕ} (R : n.Partition) (μ σ : Equiv.Perm (Fin n))
    (i j : Fin (spechtDim R)) :
    spechtMat R (μ * σ * μ⁻¹) i j =
      ∑ a : Fin (spechtDim R), ∑ b : Fin (spechtDim R),
        spechtMat R μ i a * spechtMat R σ a b * spechtMat R μ j b := by
  rw [spechtMat_mul, spechtMat_mul]
  simp only [Matrix.mul_apply, spechtMat_inv_apply, Finset.sum_mul]
  exact Finset.sum_comm

private lemma spechtMat_inv_mul_apply {n : ℕ} (R : n.Partition) (σ α : Equiv.Perm (Fin n))
    (i j : Fin (spechtDim R)) :
    spechtMat R (σ⁻¹ * α) i j =
      ∑ a : Fin (spechtDim R), spechtMat R σ a i * spechtMat R α a j := by
  rw [spechtMat_mul, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [spechtMat_inv_apply]

private lemma sum_cgCoeff_mul_spechtMat_left {n : ℕ} (R₁ R₂ R₃ : n.Partition)
    (τ : Fin (TauCeti.spechtKroneckerCoeff R₁ R₂ R₃)) (μ : Equiv.Perm (Fin n))
    (a₁ : Fin (spechtDim R₁)) (a₂ : Fin (spechtDim R₂)) (i₃ : Fin (spechtDim R₃)) :
    ∑ i₁ : Fin (spechtDim R₁), ∑ i₂ : Fin (spechtDim R₂),
        cgCoeff R₁ R₂ R₃ τ i₁ i₂ i₃ * spechtMat R₁ μ i₁ a₁ * spechtMat R₂ μ i₂ a₂ =
      ∑ k₃ : Fin (spechtDim R₃),
        cgCoeff R₁ R₂ R₃ τ a₁ a₂ k₃ * spechtMat R₃ μ i₃ k₃ := by
  have h1 :
      (∑ i₁ : Fin (spechtDim R₁), ∑ i₂ : Fin (spechtDim R₂),
          cgCoeff R₁ R₂ R₃ τ i₁ i₂ i₃ * spechtMat R₁ μ i₁ a₁ * spechtMat R₂ μ i₂ a₂) =
        ∑ i₁ : Fin (spechtDim R₁), ∑ i₂ : Fin (spechtDim R₂),
          spechtMat R₁ μ⁻¹ a₁ i₁ * spechtMat R₂ μ⁻¹ a₂ i₂ * cgCoeff R₁ R₂ R₃ τ i₁ i₂ i₃ := by
    refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ ?_
    rw [spechtMat_inv_apply, spechtMat_inv_apply]; ring
  rw [h1, cgCoeff_intertwines R₁ R₂ R₃ τ μ⁻¹ a₁ a₂ i₃]
  refine Finset.sum_congr rfl fun k₃ _ ↦ ?_
  rw [spechtMat_inv_apply]

theorem fourierCoeff_conj {n : ℕ} (R₁ R₂ R₃ : n.Partition)
    (τ₁ τ₂ : Fin (TauCeti.spechtKroneckerCoeff R₁ R₂ R₃))
    (μ σ₁ σ₂ : Equiv.Perm (Fin n)) :
    fourierCoeff R₁ R₂ R₃ τ₁ τ₂ (μ * σ₁ * μ⁻¹) (μ * σ₂ * μ⁻¹) =
      fourierCoeff R₁ R₂ R₃ τ₁ τ₂ σ₁ σ₂ := by
  rw [fourierCoeff_eq_sum_pairs, fourierCoeff_eq_sum_pairs]
  congr 1
  let P := Fin (spechtDim R₁) × Fin (spechtDim R₂)
  have hfix (i₃ : Fin (spechtDim R₃)) :
      (∑ p : P, ∑ q : P,
        cgCoeff R₁ R₂ R₃ τ₁ p.1 p.2 i₃ * cgCoeff R₁ R₂ R₃ τ₂ q.1 q.2 i₃ *
          spechtMat R₁ (μ * σ₁ * μ⁻¹) p.1 q.1 * spechtMat R₂ (μ * σ₂ * μ⁻¹) p.2 q.2) =
      ∑ a : P, ∑ b : P,
        (∑ k₃ : Fin (spechtDim R₃), cgCoeff R₁ R₂ R₃ τ₁ a.1 a.2 k₃ * spechtMat R₃ μ i₃ k₃) *
        (∑ l₃ : Fin (spechtDim R₃), cgCoeff R₁ R₂ R₃ τ₂ b.1 b.2 l₃ * spechtMat R₃ μ i₃ l₃) *
        spechtMat R₁ σ₁ a.1 b.1 * spechtMat R₂ σ₂ a.2 b.2 := by
    have hexp :
        (∑ p : P, ∑ q : P,
          cgCoeff R₁ R₂ R₃ τ₁ p.1 p.2 i₃ * cgCoeff R₁ R₂ R₃ τ₂ q.1 q.2 i₃ *
            spechtMat R₁ (μ * σ₁ * μ⁻¹) p.1 q.1 * spechtMat R₂ (μ * σ₂ * μ⁻¹) p.2 q.2) =
        ∑ p : P, ∑ q : P, ∑ a : P, ∑ b : P,
          (cgCoeff R₁ R₂ R₃ τ₁ p.1 p.2 i₃ * spechtMat R₁ μ p.1 a.1 * spechtMat R₂ μ p.2 a.2) *
          (cgCoeff R₁ R₂ R₃ τ₂ q.1 q.2 i₃ * spechtMat R₁ μ q.1 b.1 * spechtMat R₂ μ q.2 b.2) *
          (spechtMat R₁ σ₁ a.1 b.1 * spechtMat R₂ σ₂ a.2 b.2) := by
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      rw [spechtMat_conj R₁ μ σ₁ p.1 q.1, spechtMat_conj R₂ μ σ₂ p.2 q.2]
      have hprod :
          (∑ a₁, ∑ b₁, spechtMat R₁ μ p.1 a₁ * spechtMat R₁ σ₁ a₁ b₁ * spechtMat R₁ μ q.1 b₁) *
            (∑ a₂, ∑ b₂, spechtMat R₂ μ p.2 a₂ * spechtMat R₂ σ₂ a₂ b₂ * spechtMat R₂ μ q.2 b₂) =
          ∑ a : P, ∑ b : P,
            (spechtMat R₁ μ p.1 a.1 * spechtMat R₁ σ₁ a.1 b.1 * spechtMat R₁ μ q.1 b.1) *
            (spechtMat R₂ μ p.2 a.2 * spechtMat R₂ σ₂ a.2 b.2 * spechtMat R₂ μ q.2 b.2) := by
        simp only [P, Fintype.sum_prod_type]
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Finset.sum_mul_sum]
      rw [mul_assoc (cgCoeff R₁ R₂ R₃ τ₁ p.1 p.2 i₃ * cgCoeff R₁ R₂ R₃ τ₂ q.1 q.2 i₃),
        hprod, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hexp, sum_swap_four]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    simp_rw [← Finset.sum_mul, ← Finset.sum_mul_sum, mul_assoc]
    have hcg (τ : Fin (TauCeti.spechtKroneckerCoeff R₁ R₂ R₃)) (c : P) :
        (∑ p : P, cgCoeff R₁ R₂ R₃ τ p.1 p.2 i₃ *
            (spechtMat R₁ μ p.1 c.1 * spechtMat R₂ μ p.2 c.2)) =
          ∑ k₃, cgCoeff R₁ R₂ R₃ τ c.1 c.2 k₃ * spechtMat R₃ μ i₃ k₃ := by
      rw [Fintype.sum_prod_type]; simp_rw [← mul_assoc]
      exact sum_cgCoeff_mul_spechtMat_left R₁ R₂ R₃ τ μ c.1 c.2 i₃
    rw [hcg τ₁ a, hcg τ₂ b]
  rw [Finset.sum_congr rfl fun i₃ _ ↦ hfix i₃, Finset.sum_comm]
  have hmid :
      (∑ a : P, ∑ i₃ : Fin (spechtDim R₃), ∑ b : P,
        (∑ k₃, cgCoeff R₁ R₂ R₃ τ₁ a.1 a.2 k₃ * spechtMat R₃ μ i₃ k₃) *
        (∑ l₃, cgCoeff R₁ R₂ R₃ τ₂ b.1 b.2 l₃ * spechtMat R₃ μ i₃ l₃) *
        spechtMat R₁ σ₁ a.1 b.1 * spechtMat R₂ σ₂ a.2 b.2) =
      ∑ a : P, ∑ b : P,
        (∑ k₃ : Fin (spechtDim R₃),
          cgCoeff R₁ R₂ R₃ τ₁ a.1 a.2 k₃ * cgCoeff R₁ R₂ R₃ τ₂ b.1 b.2 k₃) *
        spechtMat R₁ σ₁ a.1 b.1 * spechtMat R₂ σ₂ a.2 b.2 := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp_rw [← Finset.sum_mul]
    congr 2
    have horth :
        (∑ i₃ : Fin (spechtDim R₃),
          (∑ k₃, cgCoeff R₁ R₂ R₃ τ₁ a.1 a.2 k₃ * spechtMat R₃ μ i₃ k₃) *
          (∑ l₃, cgCoeff R₁ R₂ R₃ τ₂ b.1 b.2 l₃ * spechtMat R₃ μ i₃ l₃)) =
        ∑ k₃ : Fin (spechtDim R₃), ∑ l₃ : Fin (spechtDim R₃),
          cgCoeff R₁ R₂ R₃ τ₁ a.1 a.2 k₃ * cgCoeff R₁ R₂ R₃ τ₂ b.1 b.2 l₃ *
            ∑ i₃ : Fin (spechtDim R₃), spechtMat R₃ μ⁻¹ k₃ i₃ * spechtMat R₃ μ i₃ l₃ := by
      simp_rw [Finset.sum_mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k₃ _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l₃ _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i₃ _ ↦ ?_
      rw [spechtMat_inv_apply]; ring
    rw [horth]
    refine Finset.sum_congr rfl fun k₃ _ ↦ ?_
    have hunit (l₃ : Fin (spechtDim R₃)) :
        (∑ i₃, spechtMat R₃ μ⁻¹ k₃ i₃ * spechtMat R₃ μ i₃ l₃) = if k₃ = l₃ then 1 else 0 := by
      have hmul := congrFun (congrFun (by
        rw [← spechtMat_mul, inv_mul_cancel, spechtMat_one] :
        spechtMat R₃ μ⁻¹ * spechtMat R₃ μ = 1) k₃) l₃
      simpa [Matrix.mul_apply, Matrix.one_apply] using hmul
    simp_rw [hunit, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single k₃]
    · simp
    · intro l₃ _ hl₃; simp [Ne.symm hl₃]
    · intro hnot; exact (hnot (Finset.mem_univ k₃)).elim
  rw [hmid]; simp_rw [Finset.sum_mul]
  exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm

theorem fourierElem_mem_KAlgebra {n : ℕ} (R₁ R₂ R₃ : n.Partition)
    (τ₁ τ₂ : Fin (TauCeti.spechtKroneckerCoeff R₁ R₂ R₃)) :
    fourierElem R₁ R₂ R₃ τ₁ τ₂ ∈ KAlgebra n := by
  rw [mem_KAlgebra_iff_repr_conj]
  intro μ p
  rw [permPairBasis_repr_fourierElem, permPairBasis_repr_fourierElem]
  exact congrArg Complex.ofReal (fourierCoeff_conj R₁ R₂ R₃ τ₁ τ₂ μ p.1 p.2)

/-- The Fourier basis element $Q^{R_1, R_2, R_3}_{\tau_1, \tau_2}$ viewed inside `KAlgebra n`. -/
def fourierElemK {n : ℕ} (R₁ R₂ R₃ : n.Partition)
    (τ₁ τ₂ : Fin (TauCeti.spechtKroneckerCoeff R₁ R₂ R₃)) : KAlgebra n :=
  ⟨fourierElem R₁ R₂ R₃ τ₁ τ₂, fourierElem_mem_KAlgebra R₁ R₂ R₃ τ₁ τ₂⟩

theorem fourierElemK_def {n : ℕ} (R₁ R₂ R₃ : n.Partition)
    (τ₁ τ₂ : Fin (TauCeti.spechtKroneckerCoeff R₁ R₂ R₃)) :
    fourierElemK R₁ R₂ R₃ τ₁ τ₂ =
      ⟨fourierElem R₁ R₂ R₃ τ₁ τ₂, fourierElem_mem_KAlgebra R₁ R₂ R₃ τ₁ τ₂⟩ := by rfl

@[simp]
theorem coe_fourierElemK {n : ℕ} (R₁ R₂ R₃ : n.Partition)
    (τ₁ τ₂ : Fin (TauCeti.spechtKroneckerCoeff R₁ R₂ R₃)) :
    (fourierElemK R₁ R₂ R₃ τ₁ τ₂ : PermTensorAlgebra n) = fourierElem R₁ R₂ R₃ τ₁ τ₂ := by rfl

/-! ### 2. Matrix-unit multiplication, orthogonality, and involution $S$ -/

private lemma sum_spechtMat_mul_spechtMat_inv_mul {n : ℕ} (R R' : n.Partition)
    (α : Equiv.Perm (Fin n)) (i₁ j₁ : Fin (spechtDim R)) (i'₁ j'₁ : Fin (spechtDim R')) :
    ∑ σ : Equiv.Perm (Fin n),
        spechtMat R σ i₁ j₁ * spechtMat R' (σ⁻¹ * α) i'₁ j'₁ =
      if h : R = R' then
        if h ▸ j₁ = i'₁ then
          ((n.factorial : ℝ) / (spechtDim R : ℝ)) * spechtMat R α i₁ (h.symm ▸ j'₁)
        else 0
      else 0 := by
  simp_rw [spechtMat_inv_mul_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← mul_assoc, ← Finset.sum_mul, sum_spechtMat_mul_spechtMat]
  by_cases hR : R = R'
  · subst hR; simp only [↓reduceDIte]
    by_cases hj : j₁ = i'₁
    · simp only [hj, and_true, ↓reduceIte]
      rw [Finset.sum_eq_single i₁]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · intro hnot; exact (hnot (Finset.mem_univ i₁)).elim
    · simp [hj]
  · simp [hR]

private lemma fourierCoeff_mul_sum {n : ℕ} (R₁ R₂ R₃ R'₁ R'₂ R'₃ : n.Partition)
    (τ₁ τ₂ : Fin (TauCeti.spechtKroneckerCoeff R₁ R₂ R₃))
    (τ'₁ τ'₂ : Fin (TauCeti.spechtKroneckerCoeff R'₁ R'₂ R'₃))
    (α₁ α₂ : Equiv.Perm (Fin n)) :
    ∑ σ₁ : Equiv.Perm (Fin n), ∑ σ₂ : Equiv.Perm (Fin n),
        fourierCoeff R₁ R₂ R₃ τ₁ τ₂ σ₁ σ₂ *
          fourierCoeff R'₁ R'₂ R'₃ τ'₁ τ'₂ (σ₁⁻¹ * α₁) (σ₂⁻¹ * α₂) =
      if h : R₁ = R'₁ ∧ R₂ = R'₂ ∧ R₃ = R'₃ then
        if h.1 ▸ h.2.1 ▸ h.2.2 ▸ τ₂ = τ'₁ then
          fourierCoeff R₁ R₂ R₃ τ₁ (h.1.symm ▸ h.2.1.symm ▸ h.2.2.symm ▸ τ'₂) α₁ α₂
        else 0
      else 0 := by
  let P := Fin (spechtDim R₁) × Fin (spechtDim R₂)
  let P' := Fin (spechtDim R'₁) × Fin (spechtDim R'₂)
  let A := Fin (spechtDim R₃) × P × P
  let B := Fin (spechtDim R'₃) × P' × P'
  let κ := ((spechtDim R₁ : ℝ) * (spechtDim R₂ : ℝ)) / ((n.factorial : ℝ) ^ 2)
  let κ' := ((spechtDim R'₁ : ℝ) * (spechtDim R'₂ : ℝ)) / ((n.factorial : ℝ) ^ 2)
  have hf (σ₁ σ₂ : Equiv.Perm (Fin n)) :
      fourierCoeff R₁ R₂ R₃ τ₁ τ₂ σ₁ σ₂ =
        κ * ∑ x : A, cgCoeff R₁ R₂ R₃ τ₁ x.2.1.1 x.2.1.2 x.1 *
          cgCoeff R₁ R₂ R₃ τ₂ x.2.2.1 x.2.2.2 x.1 *
          spechtMat R₁ σ₁ x.2.1.1 x.2.2.1 * spechtMat R₂ σ₂ x.2.1.2 x.2.2.2 := by
    rw [fourierCoeff_eq_sum_pairs]; simp only [κ, A, P, Fintype.sum_prod_type]
  have hf' (β₁ β₂ : Equiv.Perm (Fin n)) :
      fourierCoeff R'₁ R'₂ R'₃ τ'₁ τ'₂ β₁ β₂ =
        κ' * ∑ y : B, cgCoeff R'₁ R'₂ R'₃ τ'₁ y.2.1.1 y.2.1.2 y.1 *
          cgCoeff R'₁ R'₂ R'₃ τ'₂ y.2.2.1 y.2.2.2 y.1 *
          spechtMat R'₁ β₁ y.2.1.1 y.2.2.1 * spechtMat R'₂ β₂ y.2.1.2 y.2.2.2 := by
    rw [fourierCoeff_eq_sum_pairs]; simp only [κ', B, P', Fintype.sum_prod_type]
  have hL :
      (∑ σ₁ : Equiv.Perm (Fin n), ∑ σ₂ : Equiv.Perm (Fin n),
        fourierCoeff R₁ R₂ R₃ τ₁ τ₂ σ₁ σ₂ *
          fourierCoeff R'₁ R'₂ R'₃ τ'₁ τ'₂ (σ₁⁻¹ * α₁) (σ₂⁻¹ * α₂)) =
      κ * κ' * ∑ x : A, ∑ y : B,
        (cgCoeff R₁ R₂ R₃ τ₁ x.2.1.1 x.2.1.2 x.1 * cgCoeff R₁ R₂ R₃ τ₂ x.2.2.1 x.2.2.2 x.1) *
        (cgCoeff R'₁ R'₂ R'₃ τ'₁ y.2.1.1 y.2.1.2 y.1 *
          cgCoeff R'₁ R'₂ R'₃ τ'₂ y.2.2.1 y.2.2.2 y.1) *
        (∑ σ₁ : Equiv.Perm (Fin n),
          spechtMat R₁ σ₁ x.2.1.1 x.2.2.1 * spechtMat R'₁ (σ₁⁻¹ * α₁) y.2.1.1 y.2.2.1) *
        (∑ σ₂ : Equiv.Perm (Fin n),
          spechtMat R₂ σ₂ x.2.1.2 x.2.2.2 * spechtMat R'₂ (σ₂⁻¹ * α₂) y.2.1.2 y.2.2.2) := by
    simp_rw [hf, hf']
    have hstep (σ₁ σ₂ : Equiv.Perm (Fin n)) :
        (κ * ∑ x : A, cgCoeff R₁ R₂ R₃ τ₁ x.2.1.1 x.2.1.2 x.1 *
          cgCoeff R₁ R₂ R₃ τ₂ x.2.2.1 x.2.2.2 x.1 *
          spechtMat R₁ σ₁ x.2.1.1 x.2.2.1 * spechtMat R₂ σ₂ x.2.1.2 x.2.2.2) *
        (κ' * ∑ y : B, cgCoeff R'₁ R'₂ R'₃ τ'₁ y.2.1.1 y.2.1.2 y.1 *
          cgCoeff R'₁ R'₂ R'₃ τ'₂ y.2.2.1 y.2.2.2 y.1 *
          spechtMat R'₁ (σ₁⁻¹ * α₁) y.2.1.1 y.2.2.1 *
          spechtMat R'₂ (σ₂⁻¹ * α₂) y.2.1.2 y.2.2.2) =
        κ * κ' * ∑ x : A, ∑ y : B,
          (cgCoeff R₁ R₂ R₃ τ₁ x.2.1.1 x.2.1.2 x.1 * cgCoeff R₁ R₂ R₃ τ₂ x.2.2.1 x.2.2.2 x.1) *
          (cgCoeff R'₁ R'₂ R'₃ τ'₁ y.2.1.1 y.2.1.2 y.1 *
            cgCoeff R'₁ R'₂ R'₃ τ'₂ y.2.2.1 y.2.2.2 y.1) *
          ((spechtMat R₁ σ₁ x.2.1.1 x.2.2.1 * spechtMat R'₁ (σ₁⁻¹ * α₁) y.2.1.1 y.2.2.1) *
           (spechtMat R₂ σ₂ x.2.1.2 x.2.2.2 * spechtMat R'₂ (σ₂⁻¹ * α₂) y.2.1.2 y.2.2.2)) := by
      rw [mul_mul_mul_comm, Finset.sum_mul_sum]; congr 1
      exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
    rw [Finset.sum_congr rfl fun σ₁ _ ↦ Finset.sum_congr rfl fun σ₂ _ ↦ hstep σ₁ σ₂,
      Finset.sum_congr rfl fun σ₁ _ ↦ (Finset.mul_sum _ _ _).symm, ← Finset.mul_sum,
      sum_swap_four]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul, ← mul_assoc]
  rw [hL]; simp_rw [sum_spechtMat_mul_spechtMat_inv_mul]
  by_cases h1 : R₁ = R'₁
  · subst h1
    by_cases h2 : R₂ = R'₂
    · subst h2; simp only [↓reduceDIte]
      let N : ℝ := ((n.factorial : ℝ) / (spechtDim R₁ : ℝ)) *
        ((n.factorial : ℝ) / (spechtDim R₂ : ℝ))
      have hcoll :
          (∑ x : A, ∑ y : B,
            (cgCoeff R₁ R₂ R₃ τ₁ x.2.1.1 x.2.1.2 x.1 * cgCoeff R₁ R₂ R₃ τ₂ x.2.2.1 x.2.2.2 x.1) *
            (cgCoeff R₁ R₂ R'₃ τ'₁ y.2.1.1 y.2.1.2 y.1 *
              cgCoeff R₁ R₂ R'₃ τ'₂ y.2.2.1 y.2.2.2 y.1) *
            (if x.2.2.1 = y.2.1.1 then
              ((n.factorial : ℝ) / (spechtDim R₁ : ℝ)) * spechtMat R₁ α₁ x.2.1.1 y.2.2.1 else 0) *
            (if x.2.2.2 = y.2.1.2 then
              ((n.factorial : ℝ) / (spechtDim R₂ : ℝ)) * spechtMat R₂ α₂ x.2.1.2 y.2.2.2 else 0)) =
          N * ∑ i₃ : Fin (spechtDim R₃), ∑ p : P, ∑ q' : P, ∑ i'₃ : Fin (spechtDim R'₃),
            (cgCoeff R₁ R₂ R₃ τ₁ p.1 p.2 i₃ * cgCoeff R₁ R₂ R'₃ τ'₂ q'.1 q'.2 i'₃ *
              spechtMat R₁ α₁ p.1 q'.1 * spechtMat R₂ α₂ p.2 q'.2) *
            (∑ j₁ : Fin (spechtDim R₁), ∑ j₂ : Fin (spechtDim R₂),
              cgCoeff R₁ R₂ R₃ τ₂ j₁ j₂ i₃ * cgCoeff R₁ R₂ R'₃ τ'₁ j₁ j₂ i'₃) := by
        simp only [A, B, Fintype.sum_prod_type]
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i₃ _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
        have hq (q : P) (i'₃ : Fin (spechtDim R'₃)) :
            (∑ p' : P, ∑ q' : P,
              (cgCoeff R₁ R₂ R₃ τ₁ p.1 p.2 i₃ * cgCoeff R₁ R₂ R₃ τ₂ q.1 q.2 i₃) *
              (cgCoeff R₁ R₂ R'₃ τ'₁ p'.1 p'.2 i'₃ * cgCoeff R₁ R₂ R'₃ τ'₂ q'.1 q'.2 i'₃) *
              (if q.1 = p'.1 then
                ((n.factorial : ℝ) / (spechtDim R₁ : ℝ)) * spechtMat R₁ α₁ p.1 q'.1 else 0) *
              (if q.2 = p'.2 then
                ((n.factorial : ℝ) / (spechtDim R₂ : ℝ)) * spechtMat R₂ α₂ p.2 q'.2 else 0)) =
            N * ∑ q' : P,
              (cgCoeff R₁ R₂ R₃ τ₁ p.1 p.2 i₃ * cgCoeff R₁ R₂ R'₃ τ'₂ q'.1 q'.2 i'₃ *
                spechtMat R₁ α₁ p.1 q'.1 * spechtMat R₂ α₂ p.2 q'.2) *
              (cgCoeff R₁ R₂ R₃ τ₂ q.1 q.2 i₃ * cgCoeff R₁ R₂ R'₃ τ'₁ q.1 q.2 i'₃) := by
          rw [Finset.sum_eq_single q]
          · simp only [↓reduceIte, Finset.mul_sum]
            exact Finset.sum_congr rfl fun q' _ ↦ by dsimp only [N]; ring
          · intro p' _ hp'
            refine Finset.sum_eq_zero fun q' _ ↦ ?_
            by_cases hq1 : q.1 = p'.1
            · have hq2 : q.2 ≠ p'.2 := fun hq2 ↦ hp' (Prod.ext hq1.symm hq2.symm)
              simp [hq1, hq2]
            · simp [hq1]
          · intro hnot; exact (hnot (Finset.mem_univ q)).elim
        rw [Finset.sum_congr rfl fun q _ ↦ by
          rw [Finset.sum_congr rfl fun i'₃ _ ↦ hq q i'₃, ← Finset.mul_sum, Finset.sum_comm]]
        rw [← Finset.mul_sum]; congr 1
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q' _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i'₃ _ ↦ ?_
        rw [← Finset.mul_sum, Fintype.sum_prod_type]
      rw [hcoll]; simp_rw [cgCoeff_orthog]
      by_cases h3 : R₃ = R'₃
      · subst h3; simp only [↓reduceDIte, true_and]
        by_cases hτ : τ₂ = τ'₁
        · simp only [hτ, true_and, ↓reduceIte]
          have hnorm : κ * κ' * N = κ := by
            dsimp only [κ, κ', N]
            have hd1 : (spechtDim R₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (spechtDim_pos R₁).ne'
            have hd2 : (spechtDim R₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (spechtDim_pos R₂).ne'
            have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
            field_simp [hd1, hd2, hnf]
          rw [← mul_assoc, hnorm, fourierCoeff_eq_sum_pairs]
          congr 1
          refine Finset.sum_congr rfl fun i₃ _ ↦ Finset.sum_congr rfl fun p _ ↦
            Finset.sum_congr rfl fun q' _ ↦ ?_
          rw [Finset.sum_eq_single i₃]
          · simp
          · intro i'₃ _ hi'₃; simp [Ne.symm hi'₃]
          · intro hnot; exact (hnot (Finset.mem_univ i₃)).elim
        · simp [hτ]
      · simp [h3]
    · simp [h2]
  · simp [h1]

theorem fourierElem_mul {n : ℕ} (R₁ R₂ R₃ R'₁ R'₂ R'₃ : n.Partition)
    (τ₁ τ₂ : Fin (TauCeti.spechtKroneckerCoeff R₁ R₂ R₃))
    (τ'₁ τ'₂ : Fin (TauCeti.spechtKroneckerCoeff R'₁ R'₂ R'₃)) :
    fourierElem R₁ R₂ R₃ τ₁ τ₂ * fourierElem R'₁ R'₂ R'₃ τ'₁ τ'₂ =
      if h : R₁ = R'₁ ∧ R₂ = R'₂ ∧ R₃ = R'₃ then
        if h.1 ▸ h.2.1 ▸ h.2.2 ▸ τ₂ = τ'₁ then
          fourierElem R₁ R₂ R₃ τ₁ (h.1.symm ▸ h.2.1.symm ▸ h.2.2.symm ▸ τ'₂)
        else 0
      else 0 := by
  apply (permPairBasis n).repr.injective
  ext ⟨α₁, α₂⟩
  rw [permPairBasis_repr_mul, Fintype.sum_prod_type]
  simp_rw [permPairBasis_repr_fourierElem]
  have hreal := congrArg Complex.ofReal
    (fourierCoeff_mul_sum R₁ R₂ R₃ R'₁ R'₂ R'₃ τ₁ τ₂ τ'₁ τ'₂ α₁ α₂)
  push_cast at hreal; rw [hreal]; split_ifs <;> simp

theorem fourierElem_mul_triple {n : ℕ} {R R' : Fin 3 → n.Partition}
    (τ₁ τ₂ : Fin (TauCeti.spechtKroneckerCoeff (R 0) (R 1) (R 2)))
    (τ'₁ τ'₂ : Fin (TauCeti.spechtKroneckerCoeff (R' 0) (R' 1) (R' 2))) :
    fourierElem (R 0) (R 1) (R 2) τ₁ τ₂ * fourierElem (R' 0) (R' 1) (R' 2) τ'₁ τ'₂ =
      if h : R = R' then
        if h ▸ τ₂ = τ'₁ then
          fourierElem (R 0) (R 1) (R 2) τ₁ (h.symm ▸ τ'₂)
        else 0
      else 0 := by
  by_cases hR : R = R'
  · subst hR; rw [fourierElem_mul]; simp
  · rw [fourierElem_mul]
    split_ifs with h1 h2
    · exact (hR (funext fun i ↦ by fin_cases i <;> simp [h1.1, h1.2.1, h1.2.2])).elim
    · rfl
    · rfl

theorem fourierElemK_mul {n : ℕ} (R₁ R₂ R₃ R'₁ R'₂ R'₃ : n.Partition)
    (τ₁ τ₂ : Fin (TauCeti.spechtKroneckerCoeff R₁ R₂ R₃))
    (τ'₁ τ'₂ : Fin (TauCeti.spechtKroneckerCoeff R'₁ R'₂ R'₃)) :
    fourierElemK R₁ R₂ R₃ τ₁ τ₂ * fourierElemK R'₁ R'₂ R'₃ τ'₁ τ'₂ =
      if h : R₁ = R'₁ ∧ R₂ = R'₂ ∧ R₃ = R'₃ then
        if h.1 ▸ h.2.1 ▸ h.2.2 ▸ τ₂ = τ'₁ then
          fourierElemK R₁ R₂ R₃ τ₁ (h.1.symm ▸ h.2.1.symm ▸ h.2.2.symm ▸ τ'₂)
        else 0
      else 0 := by
  ext1
  rw [Subalgebra.coe_mul, coe_fourierElemK, coe_fourierElemK, fourierElem_mul]
  split_ifs <;> simp

theorem fourierElemK_mul_triple {n : ℕ} {R R' : Fin 3 → n.Partition}
    (τ₁ τ₂ : Fin (TauCeti.spechtKroneckerCoeff (R 0) (R 1) (R 2)))
    (τ'₁ τ'₂ : Fin (TauCeti.spechtKroneckerCoeff (R' 0) (R' 1) (R' 2))) :
    fourierElemK (R 0) (R 1) (R 2) τ₁ τ₂ * fourierElemK (R' 0) (R' 1) (R' 2) τ'₁ τ'₂ =
      if h : R = R' then
        if h ▸ τ₂ = τ'₁ then
          fourierElemK (R 0) (R 1) (R 2) τ₁ (h.symm ▸ τ'₂)
        else 0
      else 0 := by
  ext1
  rw [Subalgebra.coe_mul, coe_fourierElemK, coe_fourierElemK, fourierElem_mul_triple]
  split_ifs <;> simp

theorem fourierCoeff_inv {n : ℕ} (R₁ R₂ R₃ : n.Partition)
    (τ₁ τ₂ : Fin (TauCeti.spechtKroneckerCoeff R₁ R₂ R₃))
    (σ₁ σ₂ : Equiv.Perm (Fin n)) :
    fourierCoeff R₁ R₂ R₃ τ₁ τ₂ σ₁⁻¹ σ₂⁻¹ = fourierCoeff R₁ R₂ R₃ τ₂ τ₁ σ₁ σ₂ := by
  rw [fourierCoeff_eq_sum_pairs, fourierCoeff_eq_sum_pairs]
  congr 1
  refine Finset.sum_congr rfl fun i₃ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
  rw [spechtMat_inv_apply, spechtMat_inv_apply]; ring

theorem SInv_fourierElem {n : ℕ} (R₁ R₂ R₃ : n.Partition)
    (τ₁ τ₂ : Fin (TauCeti.spechtKroneckerCoeff R₁ R₂ R₃)) :
    SInv n (fourierElem R₁ R₂ R₃ τ₁ τ₂) = fourierElem R₁ R₂ R₃ τ₂ τ₁ := by
  apply (permPairBasis n).repr.injective
  ext ⟨σ₁, σ₂⟩
  rw [repr_SInv, permPairBasis_repr_fourierElem, permPairBasis_repr_fourierElem]
  exact congrArg Complex.ofReal (fourierCoeff_inv R₁ R₂ R₃ τ₁ τ₂ σ₁ σ₂)

theorem tensorStar_fourierElem {n : ℕ} (R₁ R₂ R₃ : n.Partition)
    (τ₁ τ₂ : Fin (TauCeti.spechtKroneckerCoeff R₁ R₂ R₃)) :
    tensorStar n (fourierElem R₁ R₂ R₃ τ₁ τ₂) = fourierElem R₁ R₂ R₃ τ₂ τ₁ := by
  apply (permPairBasis n).repr.injective
  ext ⟨σ₁, σ₂⟩
  rw [repr_tensorStar, permPairBasis_repr_fourierElem, permPairBasis_repr_fourierElem,
    Complex.star_def, Complex.conj_ofReal, fourierCoeff_inv]

theorem gInner_fourierElem {n : ℕ} (R₁ R₂ R₃ R'₁ R'₂ R'₃ : n.Partition)
    (τ₁ τ₂ : Fin (TauCeti.spechtKroneckerCoeff R₁ R₂ R₃))
    (τ'₁ τ'₂ : Fin (TauCeti.spechtKroneckerCoeff R'₁ R'₂ R'₃)) :
    gInner (fourierElem R₁ R₂ R₃ τ₁ τ₂) (fourierElem R'₁ R'₂ R'₃ τ'₁ τ'₂) =
      if h : R₁ = R'₁ ∧ R₂ = R'₂ ∧ R₃ = R'₃ then
        if h.1 ▸ h.2.1 ▸ h.2.2 ▸ τ₁ = τ'₁ ∧ h.1 ▸ h.2.1 ▸ h.2.2 ▸ τ₂ = τ'₂ then
          ((spechtDim R₁ : ℂ) * (spechtDim R₂ : ℂ) * (spechtDim R₃ : ℂ)) /
            ((n.factorial : ℂ) ^ 2)
        else 0
      else 0 := by
  have hg1 (z : PermTensorAlgebra n) :
      gInner (1 : PermTensorAlgebra n) z = (permPairBasis n).repr z (1, 1) := by
    rw [gInner_def]; simp only [permPairBasis_repr_one]
    rw [Finset.sum_eq_single (1, 1)]
    · simp
    · intro p _ hp; simp [hp]
    · intro hnot; exact (hnot (Finset.mem_univ (1, 1))).elim
  have hlink :
      gInner (fourierElem R₁ R₂ R₃ τ₁ τ₂) (fourierElem R'₁ R'₂ R'₃ τ'₁ τ'₂) =
        (permPairBasis n).repr
          (fourierElem R₁ R₂ R₃ τ₂ τ₁ * fourierElem R'₁ R'₂ R'₃ τ'₁ τ'₂) (1, 1) := by
    calc gInner (fourierElem R₁ R₂ R₃ τ₁ τ₂) (fourierElem R'₁ R'₂ R'₃ τ'₁ τ'₂)
        = gInner (fourierElem R₁ R₂ R₃ τ₁ τ₂ * 1) (fourierElem R'₁ R'₂ R'₃ τ'₁ τ'₂) := by
            rw [mul_one]
      _ = gInner (1 : PermTensorAlgebra n)
            (tensorStar n (fourierElem R₁ R₂ R₃ τ₁ τ₂) * fourierElem R'₁ R'₂ R'₃ τ'₁ τ'₂) :=
            gInner_mul_left _ _ _
      _ = (permPairBasis n).repr
            (fourierElem R₁ R₂ R₃ τ₂ τ₁ * fourierElem R'₁ R'₂ R'₃ τ'₁ τ'₂) (1, 1) := by
            rw [tensorStar_fourierElem, hg1]
  rw [hlink, fourierElem_mul]
  by_cases hR : R₁ = R'₁ ∧ R₂ = R'₂ ∧ R₃ = R'₃
  · rcases hR with ⟨rfl, rfl, rfl⟩
    simp only [↓reduceDIte, true_and]
    by_cases h1 : τ₁ = τ'₁
    · simp only [h1, true_and, ↓reduceIte, permPairBasis_repr_fourierElem,
        fourierCoeff_eq_sum_pairs, spechtMat_one, Matrix.one_apply]
      have hdiag :
          (∑ i₃ : Fin (spechtDim R₃),
            ∑ p : Fin (spechtDim R₁) × Fin (spechtDim R₂),
              ∑ q : Fin (spechtDim R₁) × Fin (spechtDim R₂),
                cgCoeff R₁ R₂ R₃ τ₂ p.1 p.2 i₃ * cgCoeff R₁ R₂ R₃ τ'₂ q.1 q.2 i₃ *
                  (if p.1 = q.1 then 1 else 0) * (if p.2 = q.2 then 1 else 0)) =
          if τ₂ = τ'₂ then (spechtDim R₃ : ℝ) else 0 := by
        have hstep (i₃ : Fin (spechtDim R₃)) (p : Fin (spechtDim R₁) × Fin (spechtDim R₂)) :
            (∑ q : Fin (spechtDim R₁) × Fin (spechtDim R₂),
              cgCoeff R₁ R₂ R₃ τ₂ p.1 p.2 i₃ * cgCoeff R₁ R₂ R₃ τ'₂ q.1 q.2 i₃ *
                (if p.1 = q.1 then 1 else 0) * (if p.2 = q.2 then 1 else 0)) =
            cgCoeff R₁ R₂ R₃ τ₂ p.1 p.2 i₃ * cgCoeff R₁ R₂ R₃ τ'₂ p.1 p.2 i₃ := by
          rw [Finset.sum_eq_single p]
          · simp
          · intro q _ hq
            by_cases hq1 : p.1 = q.1
            · have hq2 : p.2 ≠ q.2 := fun hq2 ↦ hq (Prod.ext hq1.symm hq2.symm)
              simp [hq2]
            · simp [hq1]
          · intro hnot; exact (hnot (Finset.mem_univ p)).elim
        simp_rw [hstep, Fintype.sum_prod_type]
        simp_rw [cgCoeff_orthog R₁ R₂ R₃ R₃ τ₂ τ'₂ _ _]
        simp only [↓reduceDIte, and_true]
        split_ifs <;> simp
      rw [hdiag]
      split_ifs with h2
      · push_cast; ring
      · simp
    · simp [h1]
  · simp [hR]

theorem gInner_fourierElem_triple {n : ℕ} {R R' : Fin 3 → n.Partition}
    (τ₁ τ₂ : Fin (TauCeti.spechtKroneckerCoeff (R 0) (R 1) (R 2)))
    (τ'₁ τ'₂ : Fin (TauCeti.spechtKroneckerCoeff (R' 0) (R' 1) (R' 2))) :
    gInner (fourierElem (R 0) (R 1) (R 2) τ₁ τ₂) (fourierElem (R' 0) (R' 1) (R' 2) τ'₁ τ'₂) =
      if h : R = R' then
        if h ▸ τ₁ = τ'₁ ∧ h ▸ τ₂ = τ'₂ then
          ((spechtDim (R 0) : ℂ) * (spechtDim (R 1) : ℂ) * (spechtDim (R 2) : ℂ)) /
            ((n.factorial : ℂ) ^ 2)
        else 0
      else 0 := by
  by_cases hR : R = R'
  · subst hR; rw [gInner_fourierElem]; simp
  · rw [gInner_fourierElem]
    split_ifs with h1 h2
    · exact (hR (funext fun i ↦ by fin_cases i <;> simp [h1.1, h1.2.1, h1.2.2])).elim
    · rfl
    · rfl

/-! ### 3. Fourier basis and Wedderburn–Artin matrix-algebra decomposition -/

/-- Index type for the Fourier basis of $\mathcal{K}(n)$: triples
$R = (R_0, R_1, R_2) \vdash n$ together with multiplicity indices
$(\tau_1, \tau_2) \in [\![0, g(R_0, R_1, R_2) - 1]\!]^2$. -/
abbrev FourierIndex (n : ℕ) : Type :=
  Σ R : Fin 3 → n.Partition,
    Fin (TauCeti.spechtKroneckerCoeff (R 0) (R 1) (R 2)) ×
      Fin (TauCeti.spechtKroneckerCoeff (R 0) (R 1) (R 2))

private def fin3PartitionEquiv (n : ℕ) :
    (Fin 3 → n.Partition) ≃ n.Partition × n.Partition × n.Partition where
  toFun R := (R 0, R 1, R 2)
  invFun p i := match i with | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2
  left_inv R := funext fun i ↦ by fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨a, b, c⟩; rfl

theorem card_fourierIndex (n : ℕ) :
    Fintype.card (FourierIndex n) = ribCount n := by
  rw [Fintype.card_sigma]
  simp_rw [Fintype.card_prod, Fintype.card_fin, ← sq]
  rw [Fintype.sum_equiv (fin3PartitionEquiv n)
    (fun R : Fin 3 → n.Partition ↦ TauCeti.spechtKroneckerCoeff (R 0) (R 1) (R 2) ^ 2)
    (fun p ↦ TauCeti.spechtKroneckerCoeff p.1 p.2.1 p.2.2 ^ 2) (fun _ ↦ rfl)]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  exact (ribCount_eq_sum_spechtKroneckerCoeff_sq n).symm

theorem fourierElemK_linearIndependent (n : ℕ) :
    LinearIndependent ℂ
      (fun idx : FourierIndex n ↦
        fourierElemK (idx.1 0) (idx.1 1) (idx.1 2) idx.2.1 idx.2.2) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc idx₀
  have hval := congrArg (fun x : KAlgebra n ↦ (x : PermTensorAlgebra n)) hc
  rw [AddSubmonoidClass.coe_finsetSum, ZeroMemClass.coe_zero] at hval
  simp only [SetLike.val_smul, coe_fourierElemK] at hval
  have hinner := congrArg (gInner (fourierElem (idx₀.1 0) (idx₀.1 1) (idx₀.1 2)
    idx₀.2.1 idx₀.2.2)) hval
  rw [gInner_sum_right, gInner_zero_right] at hinner
  simp_rw [gInner_smul_right, gInner_fourierElem_triple] at hinner
  rw [Finset.sum_eq_single idx₀] at hinner
  · simp only [↓reduceDIte, true_and, ↓reduceIte, mul_eq_zero] at hinner
    have hnz : (((spechtDim (idx₀.1 0) : ℂ) * (spechtDim (idx₀.1 1) : ℂ) *
        (spechtDim (idx₀.1 2) : ℂ)) / ((n.factorial : ℂ) ^ 2)) ≠ 0 := by
      refine div_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) (pow_ne_zero 2 ?_)
      · exact Nat.cast_ne_zero.mpr (spechtDim_pos _).ne'
      · exact Nat.cast_ne_zero.mpr (spechtDim_pos _).ne'
      · exact Nat.cast_ne_zero.mpr (spechtDim_pos _).ne'
      · exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    exact hinner.resolve_right hnz
  · intro idx _ hne
    by_cases hR : idx₀.1 = idx.1
    · rcases idx₀ with ⟨R, τ₁, τ₂⟩
      rcases idx with ⟨R', τ'₁, τ'₂⟩
      dsimp only at hR hne ⊢; subst hR
      have hτ : ¬ (τ₁ = τ'₁ ∧ τ₂ = τ'₂) := fun ⟨h1, h2⟩ ↦ hne (by subst h1 h2; rfl)
      simp [hτ]
    · simp [hR]
  · intro hnot; exact (hnot (Finset.mem_univ idx₀)).elim

private lemma card_fourierIndex_eq_finrank (n : ℕ) :
    Fintype.card (FourierIndex n) = Module.finrank ℂ (KAlgebra n) := by
  rw [card_fourierIndex, ribCount_def, finrank_KAlgebra]

/-- The Fourier basis $\{Q^{R_0, R_1, R_2}_{\tau_1, \tau_2}\}$ of $\mathcal{K}(n)$. -/
def fourierBasis (n : ℕ) : Module.Basis (FourierIndex n) ℂ (KAlgebra n) :=
  have _ : FiniteDimensional ℂ (KAlgebra n) := Module.Finite.of_basis (orbitBasis n)
  basisOfLinearIndependentOfCardEqFinrank'
    (fun idx : FourierIndex n ↦ fourierElemK (idx.1 0) (idx.1 1) (idx.1 2) idx.2.1 idx.2.2)
    (fourierElemK_linearIndependent n) (card_fourierIndex_eq_finrank n)

@[simp]
theorem fourierBasis_apply (n : ℕ) (idx : FourierIndex n) :
    fourierBasis n idx = fourierElemK (idx.1 0) (idx.1 1) (idx.1 2) idx.2.1 idx.2.2 := by
  have _ : FiniteDimensional ℂ (KAlgebra n) := Module.Finite.of_basis (orbitBasis n)
  rw [fourierBasis]
  exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank'
    (fun i : FourierIndex n ↦ fourierElemK (i.1 0) (i.1 1) (i.1 2) i.2.1 i.2.2)
    (fourierElemK_linearIndependent n) (card_fourierIndex_eq_finrank n)) idx

private def wedderburnArtinToLin (n : ℕ) :
    KAlgebra n →ₗ[ℂ]
      ∀ R : Fin 3 → n.Partition,
        Matrix (Fin (TauCeti.spechtKroneckerCoeff (R 0) (R 1) (R 2)))
          (Fin (TauCeti.spechtKroneckerCoeff (R 0) (R 1) (R 2))) ℂ :=
  (fourierBasis n).constr ℂ fun idx ↦ Pi.single idx.1 (Matrix.single idx.2.1 idx.2.2 (1 : ℂ))

private def wedderburnArtinInvLin (n : ℕ) :
    (∀ R : Fin 3 → n.Partition,
      Matrix (Fin (TauCeti.spechtKroneckerCoeff (R 0) (R 1) (R 2)))
        (Fin (TauCeti.spechtKroneckerCoeff (R 0) (R 1) (R 2))) ℂ) →ₗ[ℂ] KAlgebra n where
  toFun A := ∑ idx : FourierIndex n, (A idx.1 idx.2.1 idx.2.2) • fourierBasis n idx
  map_add' A B := by simp only [Pi.add_apply, Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c A := by
    simp only [RingHom.id_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.smul_sum, smul_smul]

private def wedderburnArtinLinEquiv (n : ℕ) :
    KAlgebra n ≃ₗ[ℂ]
      ∀ R : Fin 3 → n.Partition,
        Matrix (Fin (TauCeti.spechtKroneckerCoeff (R 0) (R 1) (R 2)))
          (Fin (TauCeti.spechtKroneckerCoeff (R 0) (R 1) (R 2))) ℂ :=
  LinearEquiv.ofLinearMap (wedderburnArtinToLin n) (wedderburnArtinInvLin n)
    (by
      apply LinearMap.ext; intro A
      rw [LinearMap.comp_apply, LinearMap.id_apply]
      change wedderburnArtinToLin n
        (∑ idx : FourierIndex n, (A idx.1 idx.2.1 idx.2.2) • fourierBasis n idx) = A
      rw [map_sum]
      simp_rw [map_smul, wedderburnArtinToLin, Module.Basis.constr_basis]
      ext R τ₁ τ₂
      simp only [Finset.sum_apply, Matrix.sum_apply, Pi.smul_apply, Matrix.smul_apply,
        smul_eq_mul]
      rw [Finset.sum_eq_single (⟨R, (τ₁, τ₂)⟩ : FourierIndex n)]
      · simp
      · rintro ⟨R', τ'₁, τ'₂⟩ _ hidx
        by_cases hR : R' = R
        · subst hR
          by_cases h1 : τ'₁ = τ₁
          · subst h1
            have h2 : τ'₂ ≠ τ₂ := fun h2 ↦ hidx (by subst h2; rfl)
            simp [h2]
          · simp [h1]
        · simp [Ne.symm hR]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim)
    (by
      apply (fourierBasis n).ext; intro idx
      rw [LinearMap.comp_apply, LinearMap.id_apply, wedderburnArtinToLin, Module.Basis.constr_basis]
      dsimp only [wedderburnArtinInvLin, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single idx]
      · simp
      · intro idx' _ hne
        by_cases hR : idx.1 = idx'.1
        · rcases idx with ⟨R, τ₁, τ₂⟩
          rcases idx' with ⟨R', τ'₁, τ'₂⟩
          dsimp only at hR hne ⊢
          subst hR
          by_cases h1 : τ₁ = τ'₁
          · subst h1
            have h2 : τ₂ ≠ τ'₂ := fun h2 ↦ hne (by subst h2; rfl)
            simp [h2]
          · simp [h1]
        · simp [Ne.symm hR]
      · intro hnot; exact (hnot (Finset.mem_univ idx)).elim)

/-- Wedderburn–Artin algebra isomorphism
$\mathcal{K}(n) \cong \bigoplus_{R : \mathrm{Fin}\, 3 \to \mathrm{Part}(n)}
M_{g(R_0, R_1, R_2)}(\mathbb{C})$. -/
def wedderburnArtinEquiv (n : ℕ) :
    KAlgebra n ≃ₐ[ℂ]
      ∀ R : Fin 3 → n.Partition,
        Matrix (Fin (TauCeti.spechtKroneckerCoeff (R 0) (R 1) (R 2)))
          (Fin (TauCeti.spechtKroneckerCoeff (R 0) (R 1) (R 2))) ℂ :=
  have hmul_basis : ∀ idx idx' : FourierIndex n,
      wedderburnArtinLinEquiv n (fourierBasis n idx * fourierBasis n idx') =
        wedderburnArtinLinEquiv n (fourierBasis n idx) *
          wedderburnArtinLinEquiv n (fourierBasis n idx') := by
    rintro ⟨R, τ₁, τ₂⟩ ⟨R', τ'₁, τ'₂⟩
    change wedderburnArtinToLin n
        (fourierBasis n ⟨R, (τ₁, τ₂)⟩ * fourierBasis n ⟨R', (τ'₁, τ'₂)⟩) =
      wedderburnArtinToLin n (fourierBasis n ⟨R, (τ₁, τ₂)⟩) *
        wedderburnArtinToLin n (fourierBasis n ⟨R', (τ'₁, τ'₂)⟩)
    rw [wedderburnArtinToLin, Module.Basis.constr_basis, Module.Basis.constr_basis,
      fourierBasis_apply, fourierBasis_apply]
    dsimp only
    rw [fourierElemK_mul_triple]
    ext S a b
    rw [Pi.mul_apply]
    by_cases hR : R = R'
    · subst hR
      simp only [↓reduceDIte]
      by_cases hτ : τ₂ = τ'₁
      · subst hτ
        simp only [↓reduceIte]
        rw [← fourierBasis_apply n ⟨R, (τ₁, τ'₂)⟩, Module.Basis.constr_basis]
        by_cases hS : R = S
        · subst hS; simp [Matrix.single_mul_single_same]
        · simp [Ne.symm hS]
      · simp only [hτ, ↓reduceIte, map_zero, Pi.zero_apply, Matrix.zero_apply]
        by_cases hS : R = S
        · subst hS; simp [Matrix.single_mul_single_of_ne (1 : ℂ) τ₁ τ₂ τ'₁ hτ (1 : ℂ)]
        · simp [Ne.symm hS]
    · simp only [hR, ↓reduceDIte, map_zero, Pi.zero_apply, Matrix.zero_apply]
      by_cases hRS : R = S
      · subst hRS; simp [hR]
      · simp [Ne.symm hRS]
  have hmul : ∀ x y : KAlgebra n,
      wedderburnArtinLinEquiv n (x * y) =
        wedderburnArtinLinEquiv n x * wedderburnArtinLinEquiv n y := by
    have hmul_right (idx : FourierIndex n) :
        (wedderburnArtinLinEquiv n).toLinearMap ∘ₗ LinearMap.mulLeft ℂ (fourierBasis n idx) =
          LinearMap.mulLeft ℂ (wedderburnArtinLinEquiv n (fourierBasis n idx)) ∘ₗ
            (wedderburnArtinLinEquiv n).toLinearMap :=
      (fourierBasis n).ext fun idx' ↦ hmul_basis idx idx'
    intro x y
    have hmul_left :
        (wedderburnArtinLinEquiv n).toLinearMap ∘ₗ LinearMap.mulRight ℂ y =
          LinearMap.mulRight ℂ (wedderburnArtinLinEquiv n y) ∘ₗ
            (wedderburnArtinLinEquiv n).toLinearMap :=
      (fourierBasis n).ext fun idx ↦ LinearMap.congr_fun (hmul_right idx) y
    exact LinearMap.congr_fun hmul_left x
  have hone : wedderburnArtinLinEquiv n 1 = 1 := by
    have h1 := hmul 1 ((wedderburnArtinLinEquiv n).symm 1)
    rw [one_mul, (wedderburnArtinLinEquiv n).apply_symm_apply, mul_one] at h1
    exact h1.symm
  AlgEquiv.ofLinearEquiv (wedderburnArtinLinEquiv n) hone hmul

@[simp]
theorem wedderburnArtinEquiv_fourierElemK {n : ℕ} (R : Fin 3 → n.Partition)
    (τ₁ τ₂ : Fin (TauCeti.spechtKroneckerCoeff (R 0) (R 1) (R 2))) :
    wedderburnArtinEquiv n (fourierElemK (R 0) (R 1) (R 2) τ₁ τ₂) =
      Pi.single R (Matrix.single τ₁ τ₂ (1 : ℂ)) := by
  change wedderburnArtinToLin n (fourierElemK (R 0) (R 1) (R 2) τ₁ τ₂) = _
  rw [wedderburnArtinToLin, ← fourierBasis_apply n ⟨R, (τ₁, τ₂)⟩, Module.Basis.constr_basis]

theorem wedderburnArtinEquiv_symm_single {n : ℕ} (R : Fin 3 → n.Partition)
    (τ₁ τ₂ : Fin (TauCeti.spechtKroneckerCoeff (R 0) (R 1) (R 2))) :
    (wedderburnArtinEquiv n).symm (Pi.single R (Matrix.single τ₁ τ₂ (1 : ℂ))) =
      fourierElemK (R 0) (R 1) (R 2) τ₁ τ₂ := by
  rw [← wedderburnArtinEquiv_fourierElemK, AlgEquiv.symm_apply_apply]

/-! ### 4. Proposition 1: Action of reconnection operators $T_k^{(i)}$ on Fourier basis -/

/-- Single-cycle Schur lemma on orthogonal Specht matrices: summing $D^R(\sigma)$ over the
single-cycle class $\mathcal{C}_k$ produces $(\chi_R(T_k) / d(R)) I_{d(R)}$. -/
theorem sum_singleCycleClass_spechtMat {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (R : n.Partition) (i j : Fin (spechtDim R)) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦
        ConjClasses.mk σ = singleCycleClass n k hk hkn),
      spechtMat R σ i j =
      if i = j then (normSingleCycleChar R k hk hkn : ℝ) else 0 := by
  let S : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦
      ConjClasses.mk σ = singleCycleClass n k hk hkn)
  let T : EuclideanSpace ℝ (Fin (spechtDim R)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (spechtDim R)) :=
    ∑ σ ∈ S, realSpechtRep R σ
  let TInt : Representation.IntertwiningMap (realSpechtRep R) (realSpechtRep R) :=
    { toLinearMap := T
      isIntertwining' := fun γ ↦ by
        apply LinearMap.ext; intro v
        simp only [T, LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
        refine Finset.sum_bij (fun σ _ ↦ γ⁻¹ * σ * γ) ?_ ?_ ?_ ?_
        · intro σ hσ; rw [Finset.mem_filter] at hσ ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [← hσ.2]
          exact ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨γ, by group⟩)
        · intro σ₁ _ σ₂ _ h
          calc σ₁ = γ * (γ⁻¹ * σ₁ * γ) * γ⁻¹ := by group
            _ = γ * (γ⁻¹ * σ₂ * γ) * γ⁻¹ := by rw [h]
            _ = σ₂ := by group
        · intro σ hσ; rw [Finset.mem_filter] at hσ
          refine ⟨γ * σ * γ⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by group⟩
          rw [← hσ.2]
          exact ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨γ⁻¹, by group⟩)
        · intro σ _
          change (realSpechtRep R σ * realSpechtRep R γ) v =
            (realSpechtRep R γ * realSpechtRep R (γ⁻¹ * σ * γ)) v
          rw [← map_mul, ← map_mul, show σ * γ = γ * (γ⁻¹ * σ * γ) by group] }
  have hid0 : Representation.IntertwiningMap.id (realSpechtRep R) ≠ 0 := by
    intro h0
    have h1 : (Representation.IntertwiningMap.id (realSpechtRep R))
        (EuclideanSpace.basisFun (Fin (spechtDim R)) ℝ ⟨0, spechtDim_pos R⟩) = 0 := by
      rw [h0]; rfl
    have hnorm : ‖EuclideanSpace.basisFun (Fin (spechtDim R)) ℝ ⟨0, spechtDim_pos R⟩‖ = 1 :=
      (EuclideanSpace.basisFun (Fin (spechtDim R)) ℝ).orthonormal.1 _
    rw [Representation.IntertwiningMap.id_apply] at h1
    rw [h1, norm_zero] at hnorm; exact zero_ne_one hnorm
  obtain ⟨c, hc⟩ :=
    (finrank_eq_one_iff_of_ne_zero' _ hid0).mp (finrank_intertwiningMap_realSpechtRep_self R) TInt
  have hT_eq : T = c • LinearMap.id := by
    have hlin : (c • Representation.IntertwiningMap.id (realSpechtRep R)).toLinearMap =
        c • LinearMap.id := rfl
    rw [← hlin, hc]
  have htr1 : LinearMap.trace ℝ _ T = c * (spechtDim R : ℝ) := by
    rw [hT_eq, map_smul, LinearMap.trace_id, finrank_euclideanSpace_fin, smul_eq_mul]
  have htr2 : LinearMap.trace ℝ _ T = ∑ σ ∈ S, (TauCeti.spechtChar R σ : ℝ) := by
    simp only [T, map_sum]; exact Finset.sum_congr rfl fun σ _ ↦ character_realSpechtRep R σ
  have htrℂ := congrArg Complex.ofReal (htr1.symm.trans htr2)
  push_cast at htrℂ
  have hnormC := normCentralChar_eq_sum_div R (singleCyclePartition n k hk hkn)
  rw [← singleCycleClass_def, ← normSingleCycleChar_def] at hnormC
  have hdim_ne : (spechtDim R : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (spechtDim_pos R).ne'
  have hmulC : (normSingleCycleChar R k hk hkn : ℂ) * (spechtDim R : ℂ) =
      ∑ σ ∈ S, (TauCeti.spechtChar R σ : ℂ) := by
    dsimp only [S]; rw [hnormC]; exact div_mul_cancel₀ _ hdim_ne
  have hcℝ : c = (normSingleCycleChar R k hk hkn : ℝ) :=
    Complex.ofReal_injective (mul_right_cancel₀ hdim_ne (htrℂ.trans hmulC.symm))
  let b := (EuclideanSpace.basisFun (Fin (spechtDim R)) ℝ).toBasis
  have hmat : LinearMap.toMatrix b b T = ∑ σ ∈ S, spechtMat R σ := by
    simp only [T, map_sum]; exact Finset.sum_congr rfl fun σ _ ↦ (spechtMat_def R σ).symm
  have hmat_rhs : LinearMap.toMatrix b b T = c • (1 : Matrix (Fin (spechtDim R)) _ ℝ) := by
    rw [hT_eq, map_smul, LinearMap.toMatrix_id]
  have hent := congrFun (congrFun (hmat.symm.trans hmat_rhs) i) j
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, hcℝ] at hent
  simpa [mul_ite, mul_one, mul_zero] using hent

private lemma sum_singleCycle_spechtMat_inv_mul {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (R : n.Partition) (α : Equiv.Perm (Fin n)) (i j : Fin (spechtDim R)) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦
        ConjClasses.mk σ = singleCycleClass n k hk hkn),
      spechtMat R (σ⁻¹ * α) i j =
      (normSingleCycleChar R k hk hkn : ℝ) * spechtMat R α i j := by
  simp_rw [spechtMat_inv_mul_apply]
  rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul, sum_singleCycleClass_spechtMat hk hkn R]
  rw [Finset.sum_eq_single i]
  · simp
  · intro a _ ha; simp [ha]
  · intro hnot; exact (hnot (Finset.mem_univ i)).elim

private lemma tOp_mul_fourierElem_zero {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (R : Fin 3 → n.Partition)
    (τ₁ τ₂ : Fin (TauCeti.spechtKroneckerCoeff (R 0) (R 1) (R 2)))
    (α₁ α₂ : Equiv.Perm (Fin n)) :
    (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦
        ConjClasses.mk σ = singleCycleClass n k hk hkn),
      fourierCoeff (R 0) (R 1) (R 2) τ₁ τ₂ (σ⁻¹ * α₁) α₂) =
      (normSingleCycleChar (R 0) k hk hkn : ℝ) *
        fourierCoeff (R 0) (R 1) (R 2) τ₁ τ₂ α₁ α₂ := by
  let S := Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦
    ConjClasses.mk σ = singleCycleClass n k hk hkn)
  simp_rw [fourierCoeff_eq_sum_pairs, ← Finset.mul_sum]; rw [mul_left_comm]; congr 1
  rw [Finset.sum_comm (s := S), Finset.mul_sum]; refine Finset.sum_congr rfl fun i₃ _ ↦ ?_
  rw [Finset.sum_comm (s := S), Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_comm (s := S), Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hpull :
      (∑ σ ∈ S,
        cgCoeff (R 0) (R 1) (R 2) τ₁ p.1 p.2 i₃ * cgCoeff (R 0) (R 1) (R 2) τ₂ q.1 q.2 i₃ *
          spechtMat (R 0) (σ⁻¹ * α₁) p.1 q.1 * spechtMat (R 1) α₂ p.2 q.2) =
      cgCoeff (R 0) (R 1) (R 2) τ₁ p.1 p.2 i₃ * cgCoeff (R 0) (R 1) (R 2) τ₂ q.1 q.2 i₃ *
        (∑ σ ∈ S, spechtMat (R 0) (σ⁻¹ * α₁) p.1 q.1) * spechtMat (R 1) α₂ p.2 q.2 := by
    simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [hpull, sum_singleCycle_spechtMat_inv_mul hk hkn (R 0) α₁ p.1 q.1]; ring

private lemma tOp_mul_fourierElem_one {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (R : Fin 3 → n.Partition)
    (τ₁ τ₂ : Fin (TauCeti.spechtKroneckerCoeff (R 0) (R 1) (R 2)))
    (α₁ α₂ : Equiv.Perm (Fin n)) :
    (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦
        ConjClasses.mk σ = singleCycleClass n k hk hkn),
      fourierCoeff (R 0) (R 1) (R 2) τ₁ τ₂ α₁ (σ⁻¹ * α₂)) =
      (normSingleCycleChar (R 1) k hk hkn : ℝ) *
        fourierCoeff (R 0) (R 1) (R 2) τ₁ τ₂ α₁ α₂ := by
  let S := Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦
    ConjClasses.mk σ = singleCycleClass n k hk hkn)
  simp_rw [fourierCoeff_eq_sum_pairs, ← Finset.mul_sum]; rw [mul_left_comm]; congr 1
  rw [Finset.sum_comm (s := S), Finset.mul_sum]; refine Finset.sum_congr rfl fun i₃ _ ↦ ?_
  rw [Finset.sum_comm (s := S), Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_comm (s := S), Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hpull :
      (∑ σ ∈ S,
        cgCoeff (R 0) (R 1) (R 2) τ₁ p.1 p.2 i₃ * cgCoeff (R 0) (R 1) (R 2) τ₂ q.1 q.2 i₃ *
          spechtMat (R 0) α₁ p.1 q.1 * spechtMat (R 1) (σ⁻¹ * α₂) p.2 q.2) =
      cgCoeff (R 0) (R 1) (R 2) τ₁ p.1 p.2 i₃ * cgCoeff (R 0) (R 1) (R 2) τ₂ q.1 q.2 i₃ *
        spechtMat (R 0) α₁ p.1 q.1 * (∑ σ ∈ S, spechtMat (R 1) (σ⁻¹ * α₂) p.2 q.2) := by
    simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [hpull, sum_singleCycle_spechtMat_inv_mul hk hkn (R 1) α₂ p.2 q.2]; ring

private lemma tOp_mul_fourierElem_two {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (R : Fin 3 → n.Partition)
    (τ₁ τ₂ : Fin (TauCeti.spechtKroneckerCoeff (R 0) (R 1) (R 2)))
    (α₁ α₂ : Equiv.Perm (Fin n)) :
    (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦
        ConjClasses.mk σ = singleCycleClass n k hk hkn),
      fourierCoeff (R 0) (R 1) (R 2) τ₁ τ₂ (σ⁻¹ * α₁) (σ⁻¹ * α₂)) =
      (normSingleCycleChar (R 2) k hk hkn : ℝ) *
        fourierCoeff (R 0) (R 1) (R 2) τ₁ τ₂ α₁ α₂ := by
  let S := Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦
    ConjClasses.mk σ = singleCycleClass n k hk hkn)
  let P := Fin (spechtDim (R 0)) × Fin (spechtDim (R 1))
  simp_rw [fourierCoeff_eq_sum_pairs, ← Finset.mul_sum]; rw [mul_left_comm]; congr 1
  have hinner_σ (σ : Equiv.Perm (Fin n)) :
      (∑ i₃ : Fin (spechtDim (R 2)), ∑ p : P, ∑ q : P,
        cgCoeff (R 0) (R 1) (R 2) τ₁ p.1 p.2 i₃ * cgCoeff (R 0) (R 1) (R 2) τ₂ q.1 q.2 i₃ *
          spechtMat (R 0) (σ⁻¹ * α₁) p.1 q.1 * spechtMat (R 1) (σ⁻¹ * α₂) p.2 q.2) =
      ∑ i₃ : Fin (spechtDim (R 2)), ∑ kP : P, ∑ q : P, ∑ a₃ : Fin (spechtDim (R 2)),
        cgCoeff (R 0) (R 1) (R 2) τ₁ kP.1 kP.2 a₃ * cgCoeff (R 0) (R 1) (R 2) τ₂ q.1 q.2 i₃ *
          spechtMat (R 0) α₁ kP.1 q.1 * spechtMat (R 1) α₂ kP.2 q.2 *
          spechtMat (R 2) σ a₃ i₃ := by
    refine Finset.sum_congr rfl fun i₃ _ ↦ ?_
    have hexp :
        (∑ p : P, ∑ q : P,
          cgCoeff (R 0) (R 1) (R 2) τ₁ p.1 p.2 i₃ * cgCoeff (R 0) (R 1) (R 2) τ₂ q.1 q.2 i₃ *
            spechtMat (R 0) (σ⁻¹ * α₁) p.1 q.1 * spechtMat (R 1) (σ⁻¹ * α₂) p.2 q.2) =
        ∑ p : P, ∑ q : P, ∑ kP : P,
          (spechtMat (R 0) σ kP.1 p.1 * spechtMat (R 1) σ kP.2 p.2 *
            cgCoeff (R 0) (R 1) (R 2) τ₁ p.1 p.2 i₃) *
          (cgCoeff (R 0) (R 1) (R 2) τ₂ q.1 q.2 i₃ *
            spechtMat (R 0) α₁ kP.1 q.1 * spechtMat (R 1) α₂ kP.2 q.2) := by
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      rw [spechtMat_inv_mul_apply (R 0) σ α₁ p.1 q.1, spechtMat_inv_mul_apply (R 1) σ α₂ p.2 q.2,
        mul_assoc (cgCoeff (R 0) (R 1) (R 2) τ₁ p.1 p.2 i₃ *
          cgCoeff (R 0) (R 1) (R 2) τ₂ q.1 q.2 i₃),
        Finset.sum_mul_sum, Fintype.sum_prod_type]
      simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ by ring
    have hswap :
        (∑ p : P, ∑ q : P, ∑ kP : P,
          (spechtMat (R 0) σ kP.1 p.1 * spechtMat (R 1) σ kP.2 p.2 *
            cgCoeff (R 0) (R 1) (R 2) τ₁ p.1 p.2 i₃) *
          (cgCoeff (R 0) (R 1) (R 2) τ₂ q.1 q.2 i₃ *
            spechtMat (R 0) α₁ kP.1 q.1 * spechtMat (R 1) α₂ kP.2 q.2)) =
        ∑ kP : P, ∑ q : P,
          (∑ p : P, spechtMat (R 0) σ kP.1 p.1 * spechtMat (R 1) σ kP.2 p.2 *
            cgCoeff (R 0) (R 1) (R 2) τ₁ p.1 p.2 i₃) *
          (cgCoeff (R 0) (R 1) (R 2) τ₂ q.1 q.2 i₃ *
            spechtMat (R 0) α₁ kP.1 q.1 * spechtMat (R 1) α₂ kP.2 q.2) := by
      rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun kP _ ↦ ?_
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun q _ ↦ (Finset.sum_mul _ _ _).symm
    rw [hexp, hswap]
    refine Finset.sum_congr rfl fun kP _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    have hint :
        (∑ p : P, spechtMat (R 0) σ kP.1 p.1 * spechtMat (R 1) σ kP.2 p.2 *
          cgCoeff (R 0) (R 1) (R 2) τ₁ p.1 p.2 i₃) =
        ∑ a₃ : Fin (spechtDim (R 2)),
          cgCoeff (R 0) (R 1) (R 2) τ₁ kP.1 kP.2 a₃ * spechtMat (R 2) σ a₃ i₃ := by
      rw [Fintype.sum_prod_type]
      exact cgCoeff_intertwines (R 0) (R 1) (R 2) τ₁ σ kP.1 kP.2 i₃
    rw [hint, Finset.sum_mul]; exact Finset.sum_congr rfl fun a₃ _ ↦ by ring
  rw [Finset.sum_congr rfl fun σ _ ↦ hinner_σ σ, Finset.sum_comm (s := S), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i₃ _ ↦ ?_
  rw [Finset.sum_comm (s := S), Finset.mul_sum]; refine Finset.sum_congr rfl fun kP _ ↦ ?_
  rw [Finset.sum_comm (s := S), Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Finset.sum_comm (s := S)]
  have hpull :
      (∑ a₃ : Fin (spechtDim (R 2)), ∑ σ ∈ S,
        cgCoeff (R 0) (R 1) (R 2) τ₁ kP.1 kP.2 a₃ * cgCoeff (R 0) (R 1) (R 2) τ₂ q.1 q.2 i₃ *
          spechtMat (R 0) α₁ kP.1 q.1 * spechtMat (R 1) α₂ kP.2 q.2 *
          spechtMat (R 2) σ a₃ i₃) =
      ∑ a₃ : Fin (spechtDim (R 2)),
        cgCoeff (R 0) (R 1) (R 2) τ₁ kP.1 kP.2 a₃ * cgCoeff (R 0) (R 1) (R 2) τ₂ q.1 q.2 i₃ *
          spechtMat (R 0) α₁ kP.1 q.1 * spechtMat (R 1) α₂ kP.2 q.2 *
          (∑ σ ∈ S, spechtMat (R 2) σ a₃ i₃) :=
    Finset.sum_congr rfl fun a₃ _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hpull]; dsimp only [S]
  simp_rw [sum_singleCycleClass_spechtMat hk hkn (R 2)]
  rw [Finset.sum_eq_single i₃]
  · simp only [↓reduceIte]; ring
  · intro a₃ _ ha₃; simp [ha₃]
  · intro hnot; exact (hnot (Finset.mem_univ i₃)).elim

/-- **Proposition 1 (`propTaQo`, Eq. `t1Qo`)**: every Fourier basis element
$Q^{R_0, R_1, R_2}_{\tau_1, \tau_2}$ is a simultaneous eigenvector of $T_k^{(i)}$ with
eigenvalue $\chi_{R_i}(T_k) / d(R_i)$. -/
theorem tOp_mul_fourierElem {n k : ℕ} (i : Fin 3) (hk : 1 ≤ k) (hkn : k ≤ n)
    (R : Fin 3 → n.Partition)
    (τ₁ τ₂ : Fin (TauCeti.spechtKroneckerCoeff (R 0) (R 1) (R 2))) :
    tOp n k i hk hkn * fourierElem (R 0) (R 1) (R 2) τ₁ τ₂ =
      (normSingleCycleChar (R i) k hk hkn : ℂ) •
        fourierElem (R 0) (R 1) (R 2) τ₁ τ₂ := by
  apply (permPairBasis n).repr.injective
  ext ⟨α₁, α₂⟩
  rw [permPairBasis_repr_mul, Fintype.sum_prod_type, map_smul, Finsupp.smul_apply, smul_eq_mul,
    permPairBasis_repr_fourierElem]
  simp_rw [permPairBasis_repr_tOp, permPairBasis_repr_fourierElem]
  let S : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦
      ConjClasses.mk σ = singleCycleClass n k hk hkn)
  have hreal_rhs :
      (normSingleCycleChar (R i) k hk hkn : ℂ) *
        (fourierCoeff (R 0) (R 1) (R 2) τ₁ τ₂ α₁ α₂ : ℂ) =
        (((normSingleCycleChar (R i) k hk hkn : ℝ) *
          fourierCoeff (R 0) (R 1) (R 2) τ₁ τ₂ α₁ α₂ : ℝ) : ℂ) := by push_cast; rfl
  rw [hreal_rhs]
  fin_cases i
  · have hL :
        (∑ σ₁ : Equiv.Perm (Fin n), ∑ σ₂ : Equiv.Perm (Fin n),
          (if ConjClasses.mk σ₁ = singleCycleClass n k hk hkn ∧ σ₂ = 1 then (1 : ℂ) else 0) *
            (fourierCoeff (R 0) (R 1) (R 2) τ₁ τ₂ (σ₁⁻¹ * α₁) (σ₂⁻¹ * α₂) : ℂ)) =
        ((∑ σ ∈ S, fourierCoeff (R 0) (R 1) (R 2) τ₁ τ₂ (σ⁻¹ * α₁) α₂ : ℝ) : ℂ) := by
      push_cast
      have h1 (σ₁ : Equiv.Perm (Fin n)) :
          (∑ σ₂ : Equiv.Perm (Fin n),
            (if ConjClasses.mk σ₁ = singleCycleClass n k hk hkn ∧ σ₂ = 1 then (1 : ℂ) else 0) *
              (fourierCoeff (R 0) (R 1) (R 2) τ₁ τ₂ (σ₁⁻¹ * α₁) (σ₂⁻¹ * α₂) : ℂ)) =
          if σ₁ ∈ S then
            (fourierCoeff (R 0) (R 1) (R 2) τ₁ τ₂ (σ₁⁻¹ * α₁) α₂ : ℂ) else 0 := by
        rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
        · by_cases hσ : ConjClasses.mk σ₁ = singleCycleClass n k hk hkn <;> simp [S, hσ]
        · intro σ₂ _ hσ₂; simp [hσ₂]
        · intro hnot; exact (hnot (Finset.mem_univ 1)).elim
      rw [Finset.sum_congr rfl fun σ₁ _ ↦ h1 σ₁, Finset.sum_ite_mem, Finset.univ_inter]
    rw [hL]; exact congrArg Complex.ofReal (tOp_mul_fourierElem_zero hk hkn R τ₁ τ₂ α₁ α₂)
  · have hL :
        (∑ σ₁ : Equiv.Perm (Fin n), ∑ σ₂ : Equiv.Perm (Fin n),
          (if σ₁ = 1 ∧ ConjClasses.mk σ₂ = singleCycleClass n k hk hkn then (1 : ℂ) else 0) *
            (fourierCoeff (R 0) (R 1) (R 2) τ₁ τ₂ (σ₁⁻¹ * α₁) (σ₂⁻¹ * α₂) : ℂ)) =
        ((∑ σ ∈ S, fourierCoeff (R 0) (R 1) (R 2) τ₁ τ₂ α₁ (σ⁻¹ * α₂) : ℝ) : ℂ) := by
      push_cast
      rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
      · have h1 (σ₂ : Equiv.Perm (Fin n)) :
            (if (1 : Equiv.Perm (Fin n)) = 1 ∧
                ConjClasses.mk σ₂ = singleCycleClass n k hk hkn then (1 : ℂ) else 0) *
              (fourierCoeff (R 0) (R 1) (R 2) τ₁ τ₂ ((1 : Equiv.Perm (Fin n))⁻¹ * α₁)
                (σ₂⁻¹ * α₂) : ℂ) =
            if σ₂ ∈ S then
              (fourierCoeff (R 0) (R 1) (R 2) τ₁ τ₂ α₁ (σ₂⁻¹ * α₂) : ℂ) else 0 := by
          by_cases hσ : ConjClasses.mk σ₂ = singleCycleClass n k hk hkn <;> simp [S, hσ]
        rw [Finset.sum_congr rfl fun σ₂ _ ↦ h1 σ₂, Finset.sum_ite_mem, Finset.univ_inter]
      · intro σ₁ _ hσ₁; exact Finset.sum_eq_zero fun σ₂ _ ↦ by simp [hσ₁]
      · intro hnot; exact (hnot (Finset.mem_univ 1)).elim
    rw [hL]; exact congrArg Complex.ofReal (tOp_mul_fourierElem_one hk hkn R τ₁ τ₂ α₁ α₂)
  · have hL :
        (∑ σ₁ : Equiv.Perm (Fin n), ∑ σ₂ : Equiv.Perm (Fin n),
          (if ConjClasses.mk σ₁ = singleCycleClass n k hk hkn ∧ σ₁ = σ₂ then (1 : ℂ) else 0) *
            (fourierCoeff (R 0) (R 1) (R 2) τ₁ τ₂ (σ₁⁻¹ * α₁) (σ₂⁻¹ * α₂) : ℂ)) =
        ((∑ σ ∈ S, fourierCoeff (R 0) (R 1) (R 2) τ₁ τ₂ (σ⁻¹ * α₁) (σ⁻¹ * α₂) : ℝ) : ℂ) := by
      push_cast
      have h1 (σ₁ : Equiv.Perm (Fin n)) :
          (∑ σ₂ : Equiv.Perm (Fin n),
            (if ConjClasses.mk σ₁ = singleCycleClass n k hk hkn ∧ σ₁ = σ₂ then (1 : ℂ) else 0) *
              (fourierCoeff (R 0) (R 1) (R 2) τ₁ τ₂ (σ₁⁻¹ * α₁) (σ₂⁻¹ * α₂) : ℂ)) =
          if σ₁ ∈ S then
            (fourierCoeff (R 0) (R 1) (R 2) τ₁ τ₂ (σ₁⁻¹ * α₁) (σ₁⁻¹ * α₂) : ℂ) else 0 := by
        rw [Finset.sum_eq_single σ₁]
        · by_cases hσ : ConjClasses.mk σ₁ = singleCycleClass n k hk hkn <;> simp [S, hσ]
        · intro σ₂ _ hσ₂; simp [Ne.symm hσ₂]
        · intro hnot; exact (hnot (Finset.mem_univ σ₁)).elim
      rw [Finset.sum_congr rfl fun σ₁ _ ↦ h1 σ₁, Finset.sum_ite_mem, Finset.univ_inter]
    rw [hL]; exact congrArg Complex.ofReal (tOp_mul_fourierElem_two hk hkn R τ₁ τ₂ α₁ α₂)

/-- The reconnection operator $T_k^{(i)}$ viewed as an element of `KAlgebra n`. -/
def tOpK {n k : ℕ} (i : Fin 3) (hk : 1 ≤ k) (hkn : k ≤ n) : KAlgebra n :=
  ⟨tOp n k i hk hkn, tOp_mem_KAlgebra n k i hk hkn⟩

theorem tOpK_def {n k : ℕ} (i : Fin 3) (hk : 1 ≤ k) (hkn : k ≤ n) :
    tOpK i hk hkn = ⟨tOp n k i hk hkn, tOp_mem_KAlgebra n k i hk hkn⟩ := by rfl

@[simp]
theorem coe_tOpK {n k : ℕ} (i : Fin 3) (hk : 1 ≤ k) (hkn : k ≤ n) :
    (tOpK i hk hkn : PermTensorAlgebra n) = tOp n k i hk hkn := by rfl

theorem tOpK_mul_fourierElemK {n k : ℕ} (i : Fin 3) (hk : 1 ≤ k) (hkn : k ≤ n)
    (R : Fin 3 → n.Partition)
    (τ₁ τ₂ : Fin (TauCeti.spechtKroneckerCoeff (R 0) (R 1) (R 2))) :
    tOpK i hk hkn * fourierElemK (R 0) (R 1) (R 2) τ₁ τ₂ =
      (normSingleCycleChar (R i) k hk hkn : ℂ) •
        fourierElemK (R 0) (R 1) (R 2) τ₁ τ₂ := by
  ext1; exact tOp_mul_fourierElem i hk hkn R τ₁ τ₂

/-! ### 5. Central block idempotents and center generation of $\mathcal{Z}(\mathcal{K}(n))$ -/

/-- The central block idempotent $P_R = \sum_{\tau} Q^{R_0, R_1, R_2}_{\tau, \tau}$ in
$\mathcal{K}(n)$ corresponding to the partition triple $R : \mathrm{Fin}\, 3 \to \mathrm{Part}(n)$.
-/
def centralBlockIdem {n : ℕ} (R : Fin 3 → n.Partition) : KAlgebra n :=
  ∑ τ : Fin (TauCeti.spechtKroneckerCoeff (R 0) (R 1) (R 2)),
    fourierElemK (R 0) (R 1) (R 2) τ τ

theorem centralBlockIdem_def {n : ℕ} (R : Fin 3 → n.Partition) :
    centralBlockIdem R =
      ∑ τ : Fin (TauCeti.spechtKroneckerCoeff (R 0) (R 1) (R 2)),
        fourierElemK (R 0) (R 1) (R 2) τ τ := by rfl

theorem centralBlockIdem_mul_fourierElemK {n : ℕ} (R R' : Fin 3 → n.Partition)
    (τ₁ τ₂ : Fin (TauCeti.spechtKroneckerCoeff (R' 0) (R' 1) (R' 2))) :
    centralBlockIdem R * fourierElemK (R' 0) (R' 1) (R' 2) τ₁ τ₂ =
      if R = R' then fourierElemK (R' 0) (R' 1) (R' 2) τ₁ τ₂ else 0 := by
  rw [centralBlockIdem_def, Finset.sum_mul]; simp_rw [fourierElemK_mul_triple]
  by_cases hR : R = R'
  · subst hR; simp only [↓reduceDIte, ↓reduceIte]
    rw [Finset.sum_eq_single τ₁]
    · simp
    · intro τ _ hτ; simp [hτ]
    · intro hnot; exact (hnot (Finset.mem_univ τ₁)).elim
  · simp [hR]

theorem fourierElemK_mul_centralBlockIdem {n : ℕ} (R R' : Fin 3 → n.Partition)
    (τ₁ τ₂ : Fin (TauCeti.spechtKroneckerCoeff (R' 0) (R' 1) (R' 2))) :
    fourierElemK (R' 0) (R' 1) (R' 2) τ₁ τ₂ * centralBlockIdem R =
      if R = R' then fourierElemK (R' 0) (R' 1) (R' 2) τ₁ τ₂ else 0 := by
  rw [centralBlockIdem_def, Finset.mul_sum]; simp_rw [fourierElemK_mul_triple]
  by_cases hR : R = R'
  · subst hR; simp only [↓reduceDIte, ↓reduceIte]
    rw [Finset.sum_eq_single τ₂]
    · simp
    · intro τ _ hτ; simp [Ne.symm hτ]
    · intro hnot; exact (hnot (Finset.mem_univ τ₂)).elim
  · simp [Ne.symm hR, hR]

@[simp]
theorem wedderburnArtinEquiv_centralBlockIdem {n : ℕ} (R : Fin 3 → n.Partition) :
    wedderburnArtinEquiv n (centralBlockIdem R) = Pi.single R (1 : _) := by
  rw [centralBlockIdem_def, map_sum]; simp_rw [wedderburnArtinEquiv_fourierElemK]
  ext S τ₁ τ₂; simp only [Finset.sum_apply, Matrix.sum_apply]
  by_cases hRS : R = S
  · subst hRS; simp only [Pi.single_eq_same, Matrix.single_apply, Matrix.one_apply]
    by_cases hτ : τ₁ = τ₂
    · subst hτ; rw [Finset.sum_eq_single τ₁]
      · simp
      · intro τ _ hne; simp [hne]
      · intro hnot; exact (hnot (Finset.mem_univ τ₁)).elim
    · simp only [hτ, ↓reduceIte]
      refine Finset.sum_eq_zero fun τ _ ↦ ?_
      by_cases h1 : τ = τ₁
      · subst h1; simp [hτ]
      · simp [h1]
  · simp [Ne.symm hRS]

theorem centralBlockIdem_mem_center {n : ℕ} (R : Fin 3 → n.Partition) :
    centralBlockIdem R ∈ Subalgebra.center ℂ (KAlgebra n) := by
  rw [Subalgebra.mem_center_iff]; intro y
  have hLR : LinearMap.mulLeft ℂ (centralBlockIdem R) =
      LinearMap.mulRight ℂ (centralBlockIdem R) := (fourierBasis n).ext fun idx ↦ by
    simp only [LinearMap.mulLeft_apply, LinearMap.mulRight_apply, fourierBasis_apply,
      centralBlockIdem_mul_fourierElemK, fourierElemK_mul_centralBlockIdem]
  exact (LinearMap.congr_fun hLR y).symm

theorem centralBlockIdem_mul_self {n : ℕ} (R : Fin 3 → n.Partition) :
    centralBlockIdem R * centralBlockIdem R = centralBlockIdem R := by
  apply (wedderburnArtinEquiv n).injective
  rw [map_mul, wedderburnArtinEquiv_centralBlockIdem, ← Pi.single_mul, mul_one]

theorem centralBlockIdem_mul_of_ne {n : ℕ} {R R' : Fin 3 → n.Partition} (h : R ≠ R') :
    centralBlockIdem R * centralBlockIdem R' = 0 := by
  apply (wedderburnArtinEquiv n).injective
  rw [map_mul, map_zero, wedderburnArtinEquiv_centralBlockIdem,
    wedderburnArtinEquiv_centralBlockIdem]
  ext S τ₁ τ₂
  simp only [Pi.mul_apply, Pi.zero_apply, Matrix.mul_apply, Matrix.zero_apply]
  by_cases hRS : R = S
  · subst hRS; simp [Ne.symm h]
  · simp [Ne.symm hRS]

theorem sum_centralBlockIdem_eq_one (n : ℕ) :
    ∑ R : Fin 3 → n.Partition, centralBlockIdem R = 1 := by
  apply (wedderburnArtinEquiv n).injective
  rw [map_sum, map_one]; simp_rw [wedderburnArtinEquiv_centralBlockIdem]
  ext R τ₁ τ₂; rw [Finset.sum_apply, Finset.sum_eq_single R]
  · simp
  · intro R' _ hR'; simp [Ne.symm hR']
  · intro hnot; exact (hnot (Finset.mem_univ R)).elim

theorem SInv_centralBlockIdem {n : ℕ} (R : Fin 3 → n.Partition) :
    SInv n (centralBlockIdem R : PermTensorAlgebra n) =
      (centralBlockIdem R : PermTensorAlgebra n) := by
  rw [centralBlockIdem_def, AddSubmonoidClass.coe_finsetSum, map_sum]
  exact Finset.sum_congr rfl fun τ _ ↦ by rw [coe_fourierElemK, SInv_fourierElem]

theorem mem_center_KAlgebra_iff {n : ℕ} {z : KAlgebra n} :
    z ∈ Subalgebra.center ℂ (KAlgebra n) ↔
      ∃ c : (Fin 3 → n.Partition) → ℂ, z = ∑ R : Fin 3 → n.Partition, c R • centralBlockIdem R := by
  constructor
  · intro hz
    have hcomm (R : Fin 3 → n.Partition) :
        (wedderburnArtinEquiv n z) R ∈ Set.range (Matrix.scalar
          (Fin (TauCeti.spechtKroneckerCoeff (R 0) (R 1) (R 2)))) := by
      rw [Matrix.mem_range_scalar_iff_commute_single']; intro i j
      have huz := Subalgebra.mem_center_iff.mp hz (fourierElemK (R 0) (R 1) (R 2) i j)
      simpa [Commute, SemiconjBy, map_mul] using congrArg (fun x ↦ wedderburnArtinEquiv n x R) huz
    have hscalar (R : Fin 3 → n.Partition) :
        ∃ cR : ℂ, (wedderburnArtinEquiv n z) R = cR • (1 : _) := by
      obtain ⟨cR, hcR⟩ := hcomm R; refine ⟨cR, ?_⟩
      rw [← hcR]; ext τ₁ τ₂; simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
    choose c hc using hscalar
    refine ⟨c, (wedderburnArtinEquiv n).injective ?_⟩
    rw [map_sum]; simp_rw [map_smul, wedderburnArtinEquiv_centralBlockIdem]
    ext R τ₁ τ₂; rw [Finset.sum_apply, Finset.sum_eq_single R]
    · simp [hc R]
    · intro R' _ hR'; simp [Ne.symm hR']
    · intro hnot; exact (hnot (Finset.mem_univ R)).elim
  · rintro ⟨c, rfl⟩
    exact (Subalgebra.center ℂ (KAlgebra n)).sum_mem fun R _ ↦
      (Subalgebra.center ℂ (KAlgebra n)).smul_mem (centralBlockIdem_mem_center R) _

theorem center_KAlgebra_eq_adjoin_tOp_of_kStar_le {n kTil : ℕ} (hkTil : kStar n ≤ kTil) :
    Algebra.adjoin ℂ
        { z : KAlgebra n | ∃ (k : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n) (i : Fin 3),
            k ≤ kTil ∧ z = tOpK i (by omega) hkn } =
      Subalgebra.center ℂ (KAlgebra n) := by
  let A := Algebra.adjoin ℂ
    { z : KAlgebra n | ∃ (k : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n) (i : Fin 3),
        k ≤ kTil ∧ z = tOpK i (by omega) hkn }
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]; rintro z ⟨k, hk, hkn, i, _, rfl⟩
    exact tOp_mem_center_KAlgebra n k i (by omega) hkn
  · intro z hz
    obtain ⟨c, rfl⟩ := mem_center_KAlgebra_iff.mp hz
    refine A.sum_mem fun R _ ↦ A.smul_mem ?_ _
    have hsep : ∀ R' : Fin 3 → n.Partition, R' ≠ R →
        ∃ (i : Fin 3) (k : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n), k ≤ kTil ∧
          normSingleCycleChar (R i) k (by omega) hkn ≠
            normSingleCycleChar (R' i) k (by omega) hkn := by
      intro R' hR'; by_contra hnot; push Not at hnot
      exact hR'.symm (partitionTriple_eq_of_normSingleCycleChar_eq hkTil fun i k hk hkn hkk ↦
        hnot i k hk hkn hkk)
    let factor (R' : Fin 3 → n.Partition) : KAlgebra n :=
      if hR' : R' = R then 1
      else
        let i := (hsep R' hR').choose
        let k := (hsep R' hR').choose_spec.choose
        let hk : 2 ≤ k := (hsep R' hR').choose_spec.choose_spec.choose
        let hkn : k ≤ n := (hsep R' hR').choose_spec.choose_spec.choose_spec.choose
        let lamR : ℂ := (normSingleCycleChar (R i) k (by omega) hkn : ℂ)
        let lamR' : ℂ := (normSingleCycleChar (R' i) k (by omega) hkn : ℂ)
        (lamR - lamR')⁻¹ • (tOpK i (by omega) hkn - lamR' • (1 : KAlgebra n))
    have hfactor_mem (R' : Fin 3 → n.Partition) : factor R' ∈ A := by
      dsimp only [factor]; split_ifs with hR'
      · exact A.one_mem
      · refine A.smul_mem (A.sub_mem (Algebra.subset_adjoin ?_) (A.smul_mem A.one_mem _)) _
        exact ⟨_, (hsep R' hR').choose_spec.choose_spec.choose,
          (hsep R' hR').choose_spec.choose_spec.choose_spec.choose,
          (hsep R' hR').choose,
          (hsep R' hR').choose_spec.choose_spec.choose_spec.choose_spec.1, rfl⟩
    have hfactor_scale (R' R'' : Fin 3 → n.Partition)
        (τ₁ τ₂ : Fin (TauCeti.spechtKroneckerCoeff (R'' 0) (R'' 1) (R'' 2))) :
        ∃ s : ℂ, factor R' * fourierElemK (R'' 0) (R'' 1) (R'' 2) τ₁ τ₂ =
          s • fourierElemK (R'' 0) (R'' 1) (R'' 2) τ₁ τ₂ := by
      dsimp only [factor]; split_ifs with hR'
      · exact ⟨1, by simp⟩
      · rw [smul_mul_assoc, sub_mul, tOpK_mul_fourierElemK, smul_mul_assoc, one_mul,
          ← sub_smul, smul_smul]; exact ⟨_, rfl⟩
    have hfactor_self (R' : Fin 3 → n.Partition)
        (τ₁ τ₂ : Fin (TauCeti.spechtKroneckerCoeff (R 0) (R 1) (R 2))) :
        factor R' * fourierElemK (R 0) (R 1) (R 2) τ₁ τ₂ =
          fourierElemK (R 0) (R 1) (R 2) τ₁ τ₂ := by
      dsimp only [factor]; split_ifs with hR'
      · exact one_mul _
      · rw [smul_mul_assoc, sub_mul, tOpK_mul_fourierElemK, smul_mul_assoc, one_mul,
          ← sub_smul, smul_smul]
        have hspec := (hsep R' hR').choose_spec.choose_spec.choose_spec.choose_spec.2
        have hne : ((normSingleCycleChar (R (hsep R' hR').choose) _ _ _ : ℂ) -
            (normSingleCycleChar (R' (hsep R' hR').choose) _ _ _ : ℂ)) ≠ 0 :=
          sub_ne_zero.mpr (by exact_mod_cast hspec)
        rw [inv_mul_cancel₀ hne, one_smul]
    have hfactor_kill (R' : Fin 3 → n.Partition) (hR' : R' ≠ R)
        (τ₁ τ₂ : Fin (TauCeti.spechtKroneckerCoeff (R' 0) (R' 1) (R' 2))) :
        factor R' * fourierElemK (R' 0) (R' 1) (R' 2) τ₁ τ₂ = 0 := by
      dsimp only [factor]; split_ifs with h'
      · exact (hR' h').elim
      · rw [smul_mul_assoc, sub_mul, tOpK_mul_fourierElemK, smul_mul_assoc, one_mul,
          sub_self, smul_zero]
    let L : List (Fin 3 → n.Partition) := (Finset.univ.erase R).toList
    have hL_prod_mem : (L.map factor).prod ∈ A :=
      A.list_prod_mem fun x hx ↦ by
        obtain ⟨R', _, rfl⟩ := List.mem_map.mp hx; exact hfactor_mem R'
    have hL_scale (M : List (Fin 3 → n.Partition)) (R'' : Fin 3 → n.Partition)
        (τ₁ τ₂ : Fin (TauCeti.spechtKroneckerCoeff (R'' 0) (R'' 1) (R'' 2))) :
        ∃ s : ℂ, (M.map factor).prod * fourierElemK (R'' 0) (R'' 1) (R'' 2) τ₁ τ₂ =
          s • fourierElemK (R'' 0) (R'' 1) (R'' 2) τ₁ τ₂ := by
      induction M with
      | nil => exact ⟨1, by simp⟩
      | cons a M ih =>
        obtain ⟨s, hs⟩ := ih; obtain ⟨t, ht⟩ := hfactor_scale a R'' τ₁ τ₂; refine ⟨t * s, ?_⟩
        rw [List.map_cons, List.prod_cons, mul_assoc, hs, mul_smul_comm, ht, smul_smul, mul_comm]
    have hL_self (M : List (Fin 3 → n.Partition))
        (τ₁ τ₂ : Fin (TauCeti.spechtKroneckerCoeff (R 0) (R 1) (R 2))) :
        (M.map factor).prod * fourierElemK (R 0) (R 1) (R 2) τ₁ τ₂ =
          fourierElemK (R 0) (R 1) (R 2) τ₁ τ₂ := by
      induction M with
      | nil => simp
      | cons a M ih => rw [List.map_cons, List.prod_cons, mul_assoc, ih, hfactor_self]
    have hL_kill (M : List (Fin 3 → n.Partition)) (R'' : Fin 3 → n.Partition)
        (hR'' : R'' ≠ R) (hmem : R'' ∈ M)
        (τ₁ τ₂ : Fin (TauCeti.spechtKroneckerCoeff (R'' 0) (R'' 1) (R'' 2))) :
        (M.map factor).prod * fourierElemK (R'' 0) (R'' 1) (R'' 2) τ₁ τ₂ = 0 := by
      induction M with
      | nil => cases hmem
      | cons a M ih =>
        rw [List.map_cons, List.prod_cons, mul_assoc]
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · obtain ⟨s, hs⟩ := hL_scale M R'' τ₁ τ₂
          rw [hs, mul_smul_comm, hfactor_kill R'' hR'' τ₁ τ₂, smul_zero]
        · rw [ih hmem', mul_zero]
    have hEq_lmul :
        Algebra.lmul ℂ (KAlgebra n) (L.map factor).prod =
          Algebra.lmul ℂ (KAlgebra n) (centralBlockIdem R) := by
      apply (fourierBasis n).ext; rintro ⟨R'', τ₁, τ₂⟩
      simp only [Algebra.coe_lmul_eq_mul, LinearMap.mul_apply', fourierBasis_apply,
        centralBlockIdem_mul_fourierElemK]
      by_cases hR'' : R'' = R
      · subst hR''; simp only [↓reduceIte]; exact hL_self L τ₁ τ₂
      · simp only [Ne.symm hR'', ↓reduceIte]
        exact hL_kill L R'' hR'' (Finset.mem_toList.mpr (Finset.mem_erase.mpr
          ⟨hR'', Finset.mem_univ _⟩)) τ₁ τ₂
    have hEq_prod : (L.map factor).prod = centralBlockIdem R := by
      simpa [Algebra.coe_lmul_eq_mul] using LinearMap.congr_fun hEq_lmul 1
    rwa [← hEq_prod]

/-- **Center generation (`propTkFS` / Section 3.3)**: for any $\widetilde{k}_*$ with
$k_*(n) \le \widetilde{k}_* \le n$, the central reconnection operators
$\{T_k^{(i)} : 2 \le k \le \widetilde{k}_*,\; i \in \{0, 1, 2\}\}$ algebraically generate
$\mathcal{Z}(\mathcal{K}(n))$. -/
theorem center_KAlgebra_eq_adjoin_tOp {n kTil : ℕ} (hkTil : kStar n ≤ kTil)
    (hkTil_le : kTil ≤ n) :
    Algebra.adjoin ℂ
        { z : KAlgebra n | ∃ (k : ℕ) (hk : 2 ≤ k) (hkk : k ≤ kTil) (i : Fin 3),
            z = tOpK i (by omega) (hkk.trans hkTil_le) } =
      Subalgebra.center ℂ (KAlgebra n) := by
  have hset :
      { z : KAlgebra n | ∃ (k : ℕ) (hk : 2 ≤ k) (hkk : k ≤ kTil) (i : Fin 3),
          z = tOpK i (by omega) (hkk.trans hkTil_le) } =
      { z : KAlgebra n | ∃ (k : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n) (i : Fin 3),
          k ≤ kTil ∧ z = tOpK i (by omega) hkn } := by
    ext z; constructor
    · rintro ⟨k, hk, hkk, i, rfl⟩; exact ⟨k, hk, hkk.trans hkTil_le, i, hkk, rfl⟩
    · rintro ⟨k, hk, _, i, hkk, rfl⟩; exact ⟨k, hk, hkk, i, rfl⟩
  rw [hset]; exact center_KAlgebra_eq_adjoin_tOp_of_kStar_le hkTil

end

end Papers.arxiv_2211_02544
