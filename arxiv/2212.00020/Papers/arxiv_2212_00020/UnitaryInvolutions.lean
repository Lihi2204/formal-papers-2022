module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ce Wang, "Abstract Model of Continuous-Time
   Quantum Walk Based on Bernoulli Functionals and Perfect State Transfer", arXiv:2212.00020
   (v1), https://arxiv.org/abs/2212.00020. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_00020.BernoulliSpace
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Canonical Unitary Involutions and Finite-Dimensional Subspaces

This module formalizes the canonical unitary involutions `\Xi_k` (`k \in \mathbb{N}`), their
commutativity and finite-subset products `\Xi_\sigma` (`\sigma \in \Gamma`), and the
finite-dimensional subspaces `\mathfrak{h}_L \subset \mathfrak{h}` together with the invariance
and unitary involution properties of the restricted operators `\Xi_k` (`k \in \mathbb{N}_L`) from
Ce Wang's *Abstract Model of Continuous-Time Quantum Walk Based on Bernoulli Functionals and
Perfect State Transfer* (`arXiv:2212.00020v1`).

## Main declarations

- `symmDiffSingletonEquiv`, `shiftEquiv`, `shiftOp`: the symmetric-difference involution
  `\sigma \mapsto \sigma \triangle \{k\}` on `\Gamma` and the canonical unitary involution
  `\Xi_k` on `\mathfrak{h}`.
- `shiftOp_walshL2`, `shiftOp_walshL2_ite`, `shiftOp_walshL2_indicator`: the action
  `\Xi_k Z_\sigma = \mathbf{1}_\sigma(k) Z_{\sigma \setminus \{k\}} +
  (1 - \mathbf{1}_\sigma(k)) Z_{\sigma \cup \{k\}}` on the canonical Walsh basis.
- `isSymmetric_shiftOp`, `adjoint_shiftOp`, `isSelfAdjoint_shiftOp`, `shiftOp_mul_self`,
  `shiftOp_comp_self`, `shiftOp_apply_shiftOp`, `norm_shiftOp_apply`: symmetry, self-adjointness,
  involutivity, and norm-preservation of `\Xi_k`.
- `shiftOp_comm`, `shiftProd`, `shiftProd_walshL2`, `shiftProd_walshL2_empty`, `adjoint_shiftProd`,
  `isSelfAdjoint_shiftProd`, `shiftProd_mul_self`, `shiftProd_comm`: pairwise commutativity of
  `\{\Xi_k \mid k \ge 0\}` and unitary involution properties of `\Xi_\sigma`.
- `bernoulliSubspace`, `zVecL`, `canonicalBasisL`, `finrank_bernoulliSubspace`: the
  `2^{L+1}`-dimensional Hilbert subspace
  `\mathfrak{h}_L = \mathrm{Span}\{Z_\sigma \mid \sigma \in \Gamma_L\}` and its canonical
  orthonormal basis.
- `shiftProd_mem_bernoulliSubspace`, `shiftOp_mem_bernoulliSubspace`, `shiftOpL`,
  `shiftOpL_zVecL`, `adjoint_shiftOpL`, `isSelfAdjoint_shiftOpL`, `shiftOpL_mul_self`,
  `shiftOpL_comp_self`, `shiftOpL_apply_shiftOpL`, `shiftOpL_comm`, `norm_shiftOpL_apply`:
  invariance of `\mathfrak{h}_L` under `\Xi_\sigma` (`\sigma \in \Gamma_L`) and `\Xi_k`
  (`k \in \mathbb{N}_L`), and the restricted unitary involutions on `\mathfrak{h}_L`.

## Source correspondence

- `arXiv:2212.00020v1`, Section 2, Lemma 2.1 (`lem-2-1`, `eq-2-6`): `shiftOp`, `shiftOp_walshL2`,
  `shiftOp_walshL2_ite`, `shiftOp_walshL2_indicator`.
- `arXiv:2212.00020v1`, Section 2, Lemma 2.2 (`lem-2-2`): `isSymmetric_shiftOp`, `adjoint_shiftOp`,
  `isSelfAdjoint_shiftOp`, `shiftOp_mul_self`, `shiftOp_comp_self`, `shiftOp_apply_shiftOp`,
  `norm_shiftOp_apply`.
- `arXiv:2212.00020v1`, Section 2, Equations `(2.7)`–`(2.8)`: `shiftOp_comm`, `shiftProd`,
  `shiftProd_empty`, `shiftProd_singleton`, `shiftProd_insert`, `shiftProd_walshL2`,
  `shiftProd_walshL2_empty`, `adjoint_shiftProd`, `isSelfAdjoint_shiftProd`, `shiftProd_mul_self`,
  `shiftProd_comm`.
- `arXiv:2212.00020v1`, Section 2 & Section 3, Equation `(3.1)` (`eq-3-1`): `bernoulliSubspace`,
  `instFiniteDimensionalBernoulliSubspace`, `instCompleteSpaceBernoulliSubspace`, `zVecL`,
  `canonicalBasisL`, `finrank_bernoulliSubspace`.
- `arXiv:2212.00020v1`, Section 2, Lemma 2.3 (`lem-2-3`) & Remark 2.1 (`rem-2-1`):
  `shiftProd_mem_bernoulliSubspace`, `shiftOp_mem_bernoulliSubspace`, `shiftOpL`, `coe_shiftOpL`,
  `shiftOpL_zVecL`, `adjoint_shiftOpL`, `isSelfAdjoint_shiftOpL`, `shiftOpL_mul_self`,
  `shiftOpL_comp_self`, `shiftOpL_apply_shiftOpL`, `shiftOpL_comm`, `norm_shiftOpL_apply`.

## Formalization Notes

None in Section 2 or Equation `(3.1)`.
-/

@[expose] public section

namespace Papers.arxiv_2212_00020

open scoped symmDiff

/-! ### Canonical Unitary Involutions `\Xi_k` -/

/-- The involution on `\Gamma` given by symmetric difference with the singleton `{k}`. -/
def symmDiffSingletonEquiv (k : ℕ) : Gamma ≃ Gamma where
  toFun σ := symmDiff σ {k}
  invFun σ := symmDiff σ {k}
  left_inv σ := symmDiff_symmDiff_cancel_right {k} σ
  right_inv σ := symmDiff_symmDiff_cancel_right {k} σ

@[simp]
theorem symmDiffSingletonEquiv_apply (k : ℕ) (σ : Gamma) :
    symmDiffSingletonEquiv k σ = symmDiff σ {k} := rfl

@[simp]
theorem symmDiffSingletonEquiv_symm (k : ℕ) :
    (symmDiffSingletonEquiv k).symm = symmDiffSingletonEquiv k := rfl

/-- The canonical unitary involution `\Xi_k` as a linear isometric equivalence on
`\mathfrak{h} = L^2(\Omega, \mathscr{F}, P)`. -/
noncomputable def shiftEquiv (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (k : ℕ) :
    BernoulliL2 θ ≃ₗᵢ[ℂ] BernoulliL2 θ :=
  (canonicalBasis θ hθ).repr.trans
    (HilbertBasis.mk
      ((canonicalBasis θ hθ).orthonormal.comp _ (symmDiffSingletonEquiv k).injective)
      (by
        rw [(symmDiffSingletonEquiv k).surjective.range_comp (canonicalBasis θ hθ),
          (canonicalBasis θ hθ).dense_span])).repr.symm

@[simp]
theorem shiftEquiv_walshL2 (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (k : ℕ) (σ : Gamma) :
    shiftEquiv θ hθ k (walshL2 θ hθ σ) = walshL2 θ hθ (symmDiff σ {k}) := by
  rw [shiftEquiv, LinearIsometryEquiv.trans_apply, ← canonicalBasis_apply θ hθ σ,
    (canonicalBasis θ hθ).repr_self, HilbertBasis.repr_symm_single, HilbertBasis.coe_mk,
    Function.comp_apply, symmDiffSingletonEquiv_apply, canonicalBasis_apply]

/-- The canonical unitary involution `\Xi_k` on `\mathfrak{h}` associated with
`k \in \mathbb{N}`. -/
noncomputable def shiftOp (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (k : ℕ) :
    BernoulliL2 θ →L[ℂ] BernoulliL2 θ :=
  (shiftEquiv θ hθ k).toLinearIsometry.toContinuousLinearMap

theorem shiftOp_def (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (k : ℕ) :
    shiftOp θ hθ k = (shiftEquiv θ hθ k).toLinearIsometry.toContinuousLinearMap := rfl

private lemma symmDiff_singleton_eq_ite (k : ℕ) (σ : Gamma) :
    symmDiff σ {k} = if k ∈ σ then σ \ {k} else insert k σ := by
  ext x
  simp only [Finset.mem_symmDiff, Finset.mem_singleton]
  by_cases hx : x = k <;> split_ifs <;> simp_all

/-- Action of `\Xi_k` on the canonical Walsh basis vector `Z_\sigma` via symmetric difference
`\sigma \triangle \{k\}`. -/
@[simp]
theorem shiftOp_walshL2 (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (k : ℕ) (σ : Gamma) :
    shiftOp θ hθ k (walshL2 θ hθ σ) = walshL2 θ hθ (symmDiff σ {k}) :=
  shiftEquiv_walshL2 θ hθ k σ

/-- Piecewise action of `\Xi_k` on `Z_\sigma` distinguishing `k \in \sigma` and
`k \notin \sigma`. -/
theorem shiftOp_walshL2_ite (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (k : ℕ) (σ : Gamma) :
    shiftOp θ hθ k (walshL2 θ hθ σ) =
      if k ∈ σ then walshL2 θ hθ (σ \ {k}) else walshL2 θ hθ (insert k σ) := by
  rw [shiftOp_walshL2, symmDiff_singleton_eq_ite]
  split_ifs <;> rfl

/-- Indicator expansion of `\Xi_k Z_\sigma` as
`\mathbf{1}_\sigma(k) Z_{\sigma \setminus \{k\}} +
(1 - \mathbf{1}_\sigma(k)) Z_{\sigma \cup \{k\}}`. -/
theorem shiftOp_walshL2_indicator (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (k : ℕ)
    (σ : Gamma) :
    shiftOp θ hθ k (walshL2 θ hθ σ) =
      (if k ∈ σ then (1 : ℂ) else 0) • walshL2 θ hθ (σ \ {k}) +
        (1 - if k ∈ σ then (1 : ℂ) else 0) • walshL2 θ hθ (insert k σ) := by
  rw [shiftOp_walshL2_ite]
  split_ifs <;> simp

private lemma clm_ext_walshL2 (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1)
    {A B : BernoulliL2 θ →L[ℂ] BernoulliL2 θ}
    (h : ∀ σ : Gamma, A (walshL2 θ hθ σ) = B (walshL2 θ hθ σ)) : A = B := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have hx := (canonicalBasis θ hθ).hasSum_repr x
  have hA : HasSum (fun σ ↦ (canonicalBasis θ hθ).repr x σ • A (walshL2 θ hθ σ)) (A x) := by
    simpa only [map_smul, canonicalBasis_apply] using hx.mapL A
  have hB : HasSum (fun σ ↦ (canonicalBasis θ hθ).repr x σ • B (walshL2 θ hθ σ)) (B x) := by
    simpa only [map_smul, canonicalBasis_apply] using hx.mapL B
  simp_rw [h] at hA
  exact hA.unique hB

/-- Each operator `\Xi_k` satisfies `\Xi_k^2 = I`. -/
@[simp]
theorem shiftOp_mul_self (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (k : ℕ) :
    shiftOp θ hθ k * shiftOp θ hθ k = 1 := by
  refine clm_ext_walshL2 θ hθ fun σ ↦ ?_
  simp

/-- Each operator `\Xi_k` satisfies `\Xi_k \circ \Xi_k = \mathrm{id}`. -/
theorem shiftOp_comp_self (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (k : ℕ) :
    (shiftOp θ hθ k).comp (shiftOp θ hθ k) = ContinuousLinearMap.id ℂ (BernoulliL2 θ) :=
  shiftOp_mul_self θ hθ k

/-- Applying `\Xi_k` twice to any functional `\xi \in \mathfrak{h}` returns `\xi`. -/
@[simp]
theorem shiftOp_apply_shiftOp (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (k : ℕ)
    (ξ : BernoulliL2 θ) :
    shiftOp θ hθ k (shiftOp θ hθ k ξ) = ξ :=
  DFunLike.congr_fun (shiftOp_mul_self θ hθ k) ξ

/-- Each operator `\Xi_k` preserves the `L^2` norm on `\mathfrak{h}`. -/
@[simp]
theorem norm_shiftOp_apply (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (k : ℕ)
    (ξ : BernoulliL2 θ) :
    ‖shiftOp θ hθ k ξ‖ = ‖ξ‖ :=
  (shiftEquiv θ hθ k).norm_map ξ

/-- Each operator `\Xi_k` is symmetric with respect to the inner product on `\mathfrak{h}`. -/
theorem isSymmetric_shiftOp (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (k : ℕ) :
    (shiftOp θ hθ k : BernoulliL2 θ →ₗ[ℂ] BernoulliL2 θ).IsSymmetric := by
  intro x y
  calc
    inner ℂ (shiftOp θ hθ k x) y
      = inner ℂ (shiftOp θ hθ k x) (shiftOp θ hθ k (shiftOp θ hθ k y)) := by
        rw [shiftOp_apply_shiftOp]
    _ = inner ℂ x (shiftOp θ hθ k y) :=
        (shiftEquiv θ hθ k).inner_map_map x (shiftOp θ hθ k y)

/-- Each operator `\Xi_k` equals its Hilbert space adjoint: `\Xi_k^* = \Xi_k`. -/
@[simp]
theorem adjoint_shiftOp (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (k : ℕ) :
    ContinuousLinearMap.adjoint (shiftOp θ hθ k) = shiftOp θ hθ k :=
  (isSymmetric_shiftOp θ hθ k).clm_adjoint_eq

/-- Each operator `\Xi_k` is self-adjoint on `\mathfrak{h}`. -/
theorem isSelfAdjoint_shiftOp (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (k : ℕ) :
    IsSelfAdjoint (shiftOp θ hθ k) :=
  adjoint_shiftOp θ hθ k

/-! ### Commutativity and Product Involutions `\Xi_\sigma` -/

/-- The canonical unitary involutions commute pairwise: `\Xi_j \Xi_k = \Xi_k \Xi_j`. -/
theorem shiftOp_comm (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (j k : ℕ) :
    shiftOp θ hθ j * shiftOp θ hθ k = shiftOp θ hθ k * shiftOp θ hθ j := by
  refine clm_ext_walshL2 θ hθ fun σ ↦ ?_
  change shiftOp θ hθ j (shiftOp θ hθ k (walshL2 θ hθ σ)) =
    shiftOp θ hθ k (shiftOp θ hθ j (walshL2 θ hθ σ))
  rw [shiftOp_walshL2, shiftOp_walshL2, shiftOp_walshL2, shiftOp_walshL2,
    symmDiff_assoc, symmDiff_assoc]
  congr 2
  exact symmDiff_comm _ _

/-- The product unitary involution `\Xi_\sigma = \prod_{k \in \sigma} \Xi_k` for
`\sigma \in \Gamma`. -/
noncomputable def shiftProd (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (σ : Gamma) :
    BernoulliL2 θ →L[ℂ] BernoulliL2 θ :=
  σ.noncommProd (shiftOp θ hθ) (fun j _ k _ _ ↦ shiftOp_comm θ hθ j k)

theorem shiftProd_def (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (σ : Gamma) :
    shiftProd θ hθ σ =
      σ.noncommProd (shiftOp θ hθ) (fun j _ k _ _ ↦ shiftOp_comm θ hθ j k) := rfl

@[simp]
theorem shiftProd_empty (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) :
    shiftProd θ hθ ∅ = 1 :=
  Finset.noncommProd_empty _ _

@[simp]
theorem shiftProd_singleton (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (k : ℕ) :
    shiftProd θ hθ {k} = shiftOp θ hθ k :=
  Finset.noncommProd_singleton _ _

theorem shiftProd_insert (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) {k : ℕ} {σ : Gamma}
    (hk : k ∉ σ) :
    shiftProd θ hθ (insert k σ) = shiftOp θ hθ k * shiftProd θ hθ σ :=
  Finset.noncommProd_insert_of_notMem σ k (shiftOp θ hθ) _ hk

private lemma symmDiff_singleton_eq_insert {k : ℕ} {σ : Gamma} (hk : k ∉ σ) :
    symmDiff σ {k} = insert k σ := by
  rw [symmDiff_singleton_eq_ite, ite_eq_right hk]

/-- Action of `\Xi_\sigma` on a canonical Walsh basis vector `Z_\tau`:
`\Xi_\sigma Z_\tau = Z_{\tau \triangle \sigma}`. -/
@[simp]
theorem shiftProd_walshL2 (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (σ τ : Gamma) :
    shiftProd θ hθ σ (walshL2 θ hθ τ) = walshL2 θ hθ (symmDiff τ σ) := by
  induction σ using Finset.induction_on with
  | empty =>
    rw [shiftProd_empty]
    change walshL2 θ hθ τ = walshL2 θ hθ (symmDiff τ ∅)
    simp [← Finset.bot_eq_empty]
  | insert k s hk ih =>
    rw [shiftProd_insert θ hθ hk]
    change shiftOp θ hθ k (shiftProd θ hθ s (walshL2 θ hθ τ)) =
      walshL2 θ hθ (symmDiff τ (insert k s))
    rw [ih, shiftOp_walshL2, symmDiff_assoc, symmDiff_singleton_eq_insert hk]

/-- Action of `\Xi_\sigma` on the vacuum basis vector `Z_\emptyset`:
`\Xi_\sigma Z_\emptyset = Z_\sigma`. -/
theorem shiftProd_walshL2_empty (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (σ : Gamma) :
    shiftProd θ hθ σ (walshL2 θ hθ ∅) = walshL2 θ hθ σ := by
  rw [shiftProd_walshL2]
  simp [← Finset.bot_eq_empty]

/-- Each product operator `\Xi_\sigma` preserves the `L^2` norm on `\mathfrak{h}`. -/
@[simp]
theorem norm_shiftProd_apply (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (σ : Gamma)
    (ξ : BernoulliL2 θ) :
    ‖shiftProd θ hθ σ ξ‖ = ‖ξ‖ := by
  refine Finset.noncommProd_induction σ (shiftOp θ hθ) _ (fun T ↦ ∀ x, ‖T x‖ = ‖x‖)
    (fun A B hA hB x ↦ ?_) (fun x ↦ rfl) (fun k _ ↦ norm_shiftOp_apply θ hθ k) ξ
  change ‖A (B x)‖ = ‖x‖
  rw [hA, hB]

/-- Each product operator `\Xi_\sigma` is an involution: `\Xi_\sigma^2 = I`. -/
@[simp]
theorem shiftProd_mul_self (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (σ : Gamma) :
    shiftProd θ hθ σ * shiftProd θ hθ σ = 1 := by
  refine clm_ext_walshL2 θ hθ fun τ ↦ ?_
  simp

/-- Applying `\Xi_\sigma` twice to any `\xi \in \mathfrak{h}` returns `\xi`. -/
@[simp]
theorem shiftProd_apply_shiftProd (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (σ : Gamma)
    (ξ : BernoulliL2 θ) :
    shiftProd θ hθ σ (shiftProd θ hθ σ ξ) = ξ :=
  DFunLike.congr_fun (shiftProd_mul_self θ hθ σ) ξ

/-- Each product operator `\Xi_\sigma` is symmetric on `\mathfrak{h}`. -/
theorem isSymmetric_shiftProd (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (σ : Gamma) :
    (shiftProd θ hθ σ : BernoulliL2 θ →ₗ[ℂ] BernoulliL2 θ).IsSymmetric := by
  intro x y
  let iso : BernoulliL2 θ →ₗᵢ[ℂ] BernoulliL2 θ :=
    ⟨shiftProd θ hθ σ, norm_shiftProd_apply θ hθ σ⟩
  calc
    inner ℂ (shiftProd θ hθ σ x) y
      = inner ℂ (shiftProd θ hθ σ x) (shiftProd θ hθ σ (shiftProd θ hθ σ y)) := by
        rw [shiftProd_apply_shiftProd]
    _ = inner ℂ x (shiftProd θ hθ σ y) := iso.inner_map_map x (shiftProd θ hθ σ y)

/-- Each product operator `\Xi_\sigma` equals its adjoint: `\Xi_\sigma^* = \Xi_\sigma`. -/
@[simp]
theorem adjoint_shiftProd (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (σ : Gamma) :
    ContinuousLinearMap.adjoint (shiftProd θ hθ σ) = shiftProd θ hθ σ :=
  (isSymmetric_shiftProd θ hθ σ).clm_adjoint_eq

/-- Each product operator `\Xi_\sigma` is self-adjoint on `\mathfrak{h}`. -/
theorem isSelfAdjoint_shiftProd (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (σ : Gamma) :
    IsSelfAdjoint (shiftProd θ hθ σ) :=
  adjoint_shiftProd θ hθ σ

/-- The product unitary involutions commute pairwise:
`\Xi_\sigma \Xi_\tau = \Xi_\tau \Xi_\sigma`. -/
theorem shiftProd_comm (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (σ τ : Gamma) :
    shiftProd θ hθ σ * shiftProd θ hθ τ = shiftProd θ hθ τ * shiftProd θ hθ σ := by
  refine clm_ext_walshL2 θ hθ fun γ ↦ ?_
  change shiftProd θ hθ σ (shiftProd θ hθ τ (walshL2 θ hθ γ)) =
    shiftProd θ hθ τ (shiftProd θ hθ σ (walshL2 θ hθ γ))
  rw [shiftProd_walshL2, shiftProd_walshL2, shiftProd_walshL2, shiftProd_walshL2,
    symmDiff_assoc, symmDiff_comm τ σ, ← symmDiff_assoc]

/-! ### Finite-Dimensional Subspaces `\mathfrak{h}_L` and Canonical ONB -/

/-- The finite-dimensional subspace
`\mathfrak{h}_L = \mathrm{Span}\{Z_\sigma \mid \sigma \in \Gamma_L\}` of `\mathfrak{h}`. -/
noncomputable def bernoulliSubspace (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L : ℕ) :
    Submodule ℂ (BernoulliL2 θ) :=
  Submodule.span ℂ ((walshL2 θ hθ) '' (GammaL L : Set Gamma))

theorem bernoulliSubspace_def (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L : ℕ) :
    bernoulliSubspace θ hθ L =
      Submodule.span ℂ ((walshL2 θ hθ) '' (GammaL L : Set Gamma)) := rfl

/-- Every Walsh basis vector `Z_\sigma` with `\sigma \in \Gamma_L` belongs to `\mathfrak{h}_L`. -/
theorem walshL2_mem_bernoulliSubspace (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1)
    {L : ℕ} {σ : Gamma} (hσ : σ ∈ GammaL L) :
    walshL2 θ hθ σ ∈ bernoulliSubspace θ hθ L :=
  Submodule.subset_span (Set.mem_image_of_mem _ hσ)

/-- The subspace `\mathfrak{h}_L` is finite-dimensional over `\mathbb{C}`. -/
instance instFiniteDimensionalBernoulliSubspace (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1)
    (L : ℕ) :
    FiniteDimensional ℂ ↥(bernoulliSubspace θ hθ L) :=
  FiniteDimensional.span_of_finite ℂ ((GammaL L).finite_toSet.image (walshL2 θ hθ))

/-- The subspace `\mathfrak{h}_L` is a complete inner product space (Hilbert space). -/
instance instCompleteSpaceBernoulliSubspace (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1)
    (L : ℕ) :
    CompleteSpace ↥(bernoulliSubspace θ hθ L) :=
  FiniteDimensional.completeSpace ℂ ↥(bernoulliSubspace θ hθ L)

/-- The canonical basis vector `Z_\sigma` viewed as an element of `\mathfrak{h}_L` for
`\sigma \in \Gamma_L` (and `0` otherwise). -/
noncomputable def zVecL (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L : ℕ) (σ : Gamma) :
    ↥(bernoulliSubspace θ hθ L) :=
  if hσ : σ ∈ GammaL L then ⟨walshL2 θ hθ σ, walshL2_mem_bernoulliSubspace θ hθ hσ⟩ else 0

theorem zVecL_def (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L : ℕ) (σ : Gamma) :
    zVecL θ hθ L σ =
      if hσ : σ ∈ GammaL L then ⟨walshL2 θ hθ σ, walshL2_mem_bernoulliSubspace θ hθ hσ⟩
      else 0 := rfl

theorem coe_zVecL (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) {L : ℕ} {σ : Gamma}
    (hσ : σ ∈ GammaL L) :
    (zVecL θ hθ L σ : BernoulliL2 θ) = walshL2 θ hθ σ := by
  dsimp only [zVecL]
  split_ifs
  rfl

theorem zVecL_of_notMem (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) {L : ℕ} {σ : Gamma}
    (hσ : σ ∉ GammaL L) :
    zVecL θ hθ L σ = 0 := by
  dsimp only [zVecL]
  split_ifs
  rfl

/-- Orthonormality relation `\langle Z_\sigma, Z_\tau \rangle = \delta_{\sigma,\tau}` in
`\mathfrak{h}_L` for `\sigma, \tau \in \Gamma_L`. -/
theorem inner_zVecL (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) {L : ℕ} {σ τ : Gamma}
    (hσ : σ ∈ GammaL L) (hτ : τ ∈ GammaL L) :
    inner ℂ (zVecL θ hθ L σ) (zVecL θ hθ L τ) = if σ = τ then 1 else 0 := by
  rw [Submodule.coe_inner, coe_zVecL θ hθ hσ, coe_zVecL θ hθ hτ, inner_walshL2]

/-- The family `\{Z_\sigma \mid \sigma \in \Gamma_L\}` is orthonormal in `\mathfrak{h}_L`. -/
theorem orthonormal_zVecL (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L : ℕ) :
    Orthonormal ℂ (fun σ : GammaL L ↦ zVecL θ hθ L σ.1) := by
  rw [orthonormal_iff_ite]
  intro σ τ
  rw [inner_zVecL θ hθ σ.2 τ.2]
  split_ifs with h1 h2 h2
  · rfl
  · exact False.elim (h2 (Subtype.ext h1))
  · exact False.elim (h1 (congrArg Subtype.val h2))
  · rfl

/-- The canonical orthonormal basis `\{Z_\sigma \mid \sigma \in \Gamma_L\}` of
`\mathfrak{h}_L`. -/
noncomputable def canonicalBasisL (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L : ℕ) :
    OrthonormalBasis ↥(GammaL L) ℂ ↥(bernoulliSubspace θ hθ L) :=
  OrthonormalBasis.mk (orthonormal_zVecL θ hθ L) (by
    rintro ⟨x, hx⟩ -
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨σ, hσ, rfl⟩ := hy
      refine Submodule.subset_span ⟨⟨σ, hσ⟩, ?_⟩
      ext1
      exact coe_zVecL θ hθ hσ
    | zero => exact Submodule.zero_mem _
    | add x y hx hy ihx ihy => exact Submodule.add_mem _ ihx ihy
    | smul c x hx ihx => exact Submodule.smul_mem _ c ihx)

@[simp]
theorem canonicalBasisL_apply (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L : ℕ)
    (σ : GammaL L) :
    canonicalBasisL θ hθ L σ = zVecL θ hθ L σ.1 := by
  rw [canonicalBasisL, OrthonormalBasis.coe_mk]

/-- The complex dimension of `\mathfrak{h}_L` is `2^{L+1}`. -/
theorem finrank_bernoulliSubspace (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L : ℕ) :
    Module.finrank ℂ ↥(bernoulliSubspace θ hθ L) = 2 ^ (L + 1) := by
  rw [Module.finrank_eq_card_basis (canonicalBasisL θ hθ L).toBasis, Fintype.card_coe, card_GammaL]

/-! ### Invariance of `\mathfrak{h}_L` and Restricted Operators -/

/-- For each `\sigma \in \Gamma_L`, the product involution `\Xi_\sigma` leaves `\mathfrak{h}_L`
invariant. -/
theorem shiftProd_mem_bernoulliSubspace (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1)
    {L : ℕ} {σ : Gamma} (hσ : σ ∈ GammaL L) {ξ : BernoulliL2 θ}
    (hξ : ξ ∈ bernoulliSubspace θ hθ L) :
    shiftProd θ hθ σ ξ ∈ bernoulliSubspace θ hθ L := by
  induction hξ using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨τ, hτ, rfl⟩ := hy
    rw [shiftProd_walshL2]
    exact walshL2_mem_bernoulliSubspace θ hθ (symmDiff_mem_GammaL hτ hσ)
  | zero =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | add x y hx hy ihx ihy =>
    rw [map_add]
    exact Submodule.add_mem _ ihx ihy
  | smul c x hx ihx =>
    rw [map_smul]
    exact Submodule.smul_mem _ c ihx

/-- For each `k \in \mathbb{N}_L`, the canonical unitary involution `\Xi_k` leaves
`\mathfrak{h}_L` invariant. -/
theorem shiftOp_mem_bernoulliSubspace (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1)
    {L k : ℕ} (hk : k ∈ natPrefix L) {ξ : BernoulliL2 θ}
    (hξ : ξ ∈ bernoulliSubspace θ hθ L) :
    shiftOp θ hθ k ξ ∈ bernoulliSubspace θ hθ L := by
  have hkL : ({k} : Gamma) ∈ GammaL L :=
    (mem_GammaL_iff L {k}).mpr (Finset.singleton_subset_iff.mpr hk)
  simpa only [shiftProd_singleton] using shiftProd_mem_bernoulliSubspace θ hθ hkL hξ

/-- The restriction of `\Xi_k` to `\mathfrak{h}_L` for `k \in \mathbb{N}_L`. -/
noncomputable def shiftOpL (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L k : ℕ)
    (hk : k ∈ natPrefix L) :
    ↥(bernoulliSubspace θ hθ L) →L[ℂ] ↥(bernoulliSubspace θ hθ L) :=
  (shiftOp θ hθ k).restrict fun _ (hξ : _ ∈ bernoulliSubspace θ hθ L) ↦
    shiftOp_mem_bernoulliSubspace θ hθ hk hξ

theorem shiftOpL_def (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L k : ℕ)
    (hk : k ∈ natPrefix L) :
    shiftOpL θ hθ L k hk =
      (shiftOp θ hθ k).restrict fun _ hξ ↦ shiftOp_mem_bernoulliSubspace θ hθ hk hξ := rfl

@[simp]
theorem coe_shiftOpL (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L k : ℕ)
    (hk : k ∈ natPrefix L) (ξ : ↥(bernoulliSubspace θ hθ L)) :
    (shiftOpL θ hθ L k hk ξ : BernoulliL2 θ) = shiftOp θ hθ k (ξ : BernoulliL2 θ) :=
  rfl

/-- Action of the restricted operator `\Xi_k` on `Z_\sigma \in \mathfrak{h}_L`. -/
@[simp]
theorem shiftOpL_zVecL (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L k : ℕ)
    (hk : k ∈ natPrefix L) {σ : Gamma} (hσ : σ ∈ GammaL L) :
    shiftOpL θ hθ L k hk (zVecL θ hθ L σ) = zVecL θ hθ L (symmDiff σ {k}) := by
  have hkL : ({k} : Gamma) ∈ GammaL L :=
    (mem_GammaL_iff L {k}).mpr (Finset.singleton_subset_iff.mpr hk)
  ext1
  rw [coe_shiftOpL, coe_zVecL θ hθ hσ, shiftOp_walshL2,
    coe_zVecL θ hθ (symmDiff_mem_GammaL hσ hkL)]

/-- Piecewise action of the restricted operator `\Xi_k` on `Z_\sigma \in \mathfrak{h}_L`. -/
theorem shiftOpL_zVecL_ite (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L k : ℕ)
    (hk : k ∈ natPrefix L) {σ : Gamma} (hσ : σ ∈ GammaL L) :
    shiftOpL θ hθ L k hk (zVecL θ hθ L σ) =
      if k ∈ σ then zVecL θ hθ L (σ \ {k}) else zVecL θ hθ L (insert k σ) := by
  rw [shiftOpL_zVecL θ hθ L k hk hσ, symmDiff_singleton_eq_ite]
  split_ifs <;> rfl

/-- Each restricted operator `\Xi_k` on `\mathfrak{h}_L` is symmetric. -/
theorem isSymmetric_shiftOpL (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L k : ℕ)
    (hk : k ∈ natPrefix L) :
    (shiftOpL θ hθ L k hk :
      ↥(bernoulliSubspace θ hθ L) →ₗ[ℂ] ↥(bernoulliSubspace θ hθ L)).IsSymmetric := by
  intro x y
  simp only [Submodule.coe_inner]
  exact isSymmetric_shiftOp θ hθ k x y

/-- Each restricted operator `\Xi_k` on `\mathfrak{h}_L` equals its adjoint. -/
@[simp]
theorem adjoint_shiftOpL (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L k : ℕ)
    (hk : k ∈ natPrefix L) :
    ContinuousLinearMap.adjoint (shiftOpL θ hθ L k hk) = shiftOpL θ hθ L k hk :=
  (isSymmetric_shiftOpL θ hθ L k hk).clm_adjoint_eq

/-- Each restricted operator `\Xi_k` on `\mathfrak{h}_L` is self-adjoint. -/
theorem isSelfAdjoint_shiftOpL (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L k : ℕ)
    (hk : k ∈ natPrefix L) :
    IsSelfAdjoint (shiftOpL θ hθ L k hk) :=
  adjoint_shiftOpL θ hθ L k hk

/-- Each restricted operator `\Xi_k` on `\mathfrak{h}_L` satisfies `\Xi_k^2 = I`. -/
@[simp]
theorem shiftOpL_mul_self (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L k : ℕ)
    (hk : k ∈ natPrefix L) :
    shiftOpL θ hθ L k hk * shiftOpL θ hθ L k hk = 1 := by
  refine ContinuousLinearMap.ext fun x ↦ Subtype.ext ?_
  change shiftOp θ hθ k (shiftOp θ hθ k (x : BernoulliL2 θ)) = x
  exact shiftOp_apply_shiftOp θ hθ k x

/-- Each restricted operator `\Xi_k` on `\mathfrak{h}_L` satisfies
`\Xi_k \circ \Xi_k = \mathrm{id}`. -/
theorem shiftOpL_comp_self (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L k : ℕ)
    (hk : k ∈ natPrefix L) :
    (shiftOpL θ hθ L k hk).comp (shiftOpL θ hθ L k hk) =
      ContinuousLinearMap.id ℂ ↥(bernoulliSubspace θ hθ L) :=
  shiftOpL_mul_self θ hθ L k hk

/-- Applying the restricted operator `\Xi_k` twice to `\xi \in \mathfrak{h}_L` returns
`\xi`. -/
@[simp]
theorem shiftOpL_apply_shiftOpL (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L k : ℕ)
    (hk : k ∈ natPrefix L) (ξ : ↥(bernoulliSubspace θ hθ L)) :
    shiftOpL θ hθ L k hk (shiftOpL θ hθ L k hk ξ) = ξ :=
  DFunLike.congr_fun (shiftOpL_mul_self θ hθ L k hk) ξ

/-- The restricted operators `\Xi_j` and `\Xi_k` on `\mathfrak{h}_L` commute for all
`j, k \in \mathbb{N}_L`. -/
theorem shiftOpL_comm (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L j k : ℕ)
    (hj : j ∈ natPrefix L) (hk : k ∈ natPrefix L) :
    shiftOpL θ hθ L j hj * shiftOpL θ hθ L k hk =
      shiftOpL θ hθ L k hk * shiftOpL θ hθ L j hj := by
  refine ContinuousLinearMap.ext fun x ↦ Subtype.ext ?_
  exact DFunLike.congr_fun (shiftOp_comm θ hθ j k) (x : BernoulliL2 θ)

/-- Each restricted operator `\Xi_k` preserves the norm on `\mathfrak{h}_L`. -/
theorem norm_shiftOpL_apply (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L k : ℕ)
    (hk : k ∈ natPrefix L) (ξ : ↥(bernoulliSubspace θ hθ L)) :
    ‖shiftOpL θ hθ L k hk ξ‖ = ‖ξ‖ := by
  change ‖(shiftOpL θ hθ L k hk ξ : BernoulliL2 θ)‖ = ‖(ξ : BernoulliL2 θ)‖
  rw [coe_shiftOpL, norm_shiftOp_apply]

end Papers.arxiv_2212_00020
