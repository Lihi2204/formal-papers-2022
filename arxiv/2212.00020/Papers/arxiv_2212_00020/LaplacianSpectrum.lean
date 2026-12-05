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

public import Papers.arxiv_2212_00020.UnitaryInvolutions
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Discrete Laplacian, Hadamard–Walsh Operators, and Spectral Structure

This module formalizes the discrete Laplacian `\Delta_L` on the `2^{L+1}`-dimensional Hilbert
space `\mathfrak{h}_L`, the commutative family of Hadamard–Walsh projection-like operators
`\widehat{\Xi}^{(L)}_\sigma`, the dual Walsh orthonormal basis
`\{\widehat{Z}^{(L)}_\sigma \mid \sigma \in \Gamma_L\}`, the diagonal spectral representation of
`\Delta_L`, and its complete spectrum and eigenspace decomposition from Subsection 3.1 of Ce Wang's
*Abstract Model of Continuous-Time Quantum Walk Based on Bernoulli Functionals and Perfect State
Transfer* (`arXiv:2212.00020v1`).

## Main declarations

- `laplacianL`, `laplacianL_def`, `isSymmetric_laplacianL`, `adjoint_laplacianL`,
  `isSelfAdjoint_laplacianL`: the discrete Laplacian
  `\Delta_L = \sum_{k=0}^L (I - \Xi_k)` on `\mathfrak{h}_L` and its self-adjointness.
- `signCoeff`, `signCoeff_def`, `signCoeff_eq_two_mul_sub_one`, `signCoeff_mul_self`,
  `prod_signCoeff_eq_neg_one_pow`: the Walsh sign character
  `\mathcal{E}_\sigma(k) = 2\mathbf{1}_\sigma(k) - 1`.
- `hatShiftOpL`, `hatShiftOpL_def`, `isSymmetric_hatShiftOpL`, `adjoint_hatShiftOpL`,
  `isSelfAdjoint_hatShiftOpL`, `hatShiftOpL_mul_self`, `hatShiftOpL_mul_of_ne`, `hatShiftOpL_mul`:
  the operators `\widehat{\Xi}^{(L)}_\sigma = \prod_{k=0}^L (I + \mathcal{E}_\sigma(k)\Xi_k)`
  and their orthogonality/idempotence relations.
- `hatWalshVec`, `hatWalshVec_def`, `hatShiftOpL_apply_empty`, `inner_hatWalshVec`,
  `orthonormal_hatWalshVec`, `hatWalshBasis`, `hatWalshBasis_apply`: the dual Walsh orthonormal
  basis `\{\widehat{Z}^{(L)}_\sigma \mid \sigma \in \Gamma_L\}` of `\mathfrak{h}_L`.
- `shiftOpL_hatWalshVec`, `laplacianL_hatWalshVec`, `laplacianL_eq_sum_dirac`: simultaneous
  diagonalization of `\Xi_k` and `\Delta_L` on the dual Walsh orthonormal basis.
- `erratum_spectrum_laplacianL_ne`, `erratum_spectrum_laplacianL_zero`, `spectrum_laplacianL_eq`,
  `eigenspace_laplacianL_eq`: counterexamples showing that `2(L + 1)` belongs to
  `\mathrm{Spec}(\Delta_L)` (contrary to the printed range `\{2k \mid k \in \mathbb{N}_L\}` in
  `eq-3-7`), together with the repaired spectrum `\{2k \mid k \in \mathbb{N}_{L+1}\}` and exact
  eigenspaces.

## Source correspondence

- `arXiv:2212.00020v1`, Subsection 3.1, Equation `(3.2)` (`eq-3-2`): `laplacianL`,
  `laplacianL_def`, `isSymmetric_laplacianL`, `adjoint_laplacianL`, `isSelfAdjoint_laplacianL`.
- `arXiv:2212.00020v1`, Subsection 3.1, Proposition 3.1 (`prop-3-1`, `eq-3-3`): `signCoeff`,
  `hatShiftOpL`, `hatShiftOpL_mul_self`, `hatShiftOpL_mul_of_ne`, `hatShiftOpL_mul`.
- `arXiv:2212.00020v1`, Subsection 3.1, Theorem 3.2 (`thr-3-2`, `eq-3-4`): `hatWalshVec`,
  `hatShiftOpL_apply_empty`, `inner_hatWalshVec`, `orthonormal_hatWalshVec`, `hatWalshBasis`.
- `arXiv:2212.00020v1`, Subsection 3.1, Proposition 3.3 (`prop-3-3`): `shiftOpL_hatWalshVec`.
- `arXiv:2212.00020v1`, Subsection 3.1, Theorem 3.4 (`thr-3-4`, `eq-3-5`, `eq-3-6`):
  `laplacianL_hatWalshVec`, `laplacianL_eq_sum_dirac`.
- `arXiv:2212.00020v1`, Subsection 3.1, unnumbered Corollary (`eq-3-7`, lines 416–423):
  `erratum_spectrum_laplacianL_ne`, `erratum_spectrum_laplacianL_zero`, `spectrum_laplacianL_eq`,
  `eigenspace_laplacianL_eq`.

## Formalization Notes

- `arXiv:2212.00020v1`, Subsection 3.1, unnumbered Corollary (`eq-3-7`, lines 416–423): the source
  states `\mathrm{Spec}(\Delta_L) = \{2k \mid k \in \mathbb{N}_L\}` where
  `\mathbb{N}_L = \{0, \dots, L\}`, omitting the eigenvalue `2(L + 1)` corresponding to
  `\sigma = \emptyset \in \Gamma_L` (`\#(\emptyset) = 0`), for which
  `\Delta_L \widehat{Z}^{(L)}_\emptyset = 2(L + 1)\widehat{Z}^{(L)}_\emptyset`. Formalized in
  `erratum_spectrum_laplacianL_ne` (for all `L \ge 0`) and `erratum_spectrum_laplacianL_zero` (at
  `L = 0`), and repaired to `k \in \mathbb{N}_{L+1} = \{0, \dots, L + 1\}` in
  `spectrum_laplacianL_eq` and `eigenspace_laplacianL_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2212_00020

open scoped symmDiff

/-! ### Discrete Laplacian `\Delta_L` -/

/-- The discrete Laplacian `\Delta_L = \sum_{k=0}^L (I - \Xi_k)` acting on
`\mathfrak{h}_L`. -/
noncomputable def laplacianL (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L : ℕ) :
    ↥(bernoulliSubspace θ hθ L) →L[ℂ] ↥(bernoulliSubspace θ hθ L) :=
  ∑ k ∈ (natPrefix L).attach, (1 - shiftOpL θ hθ L k.1 k.2)

theorem laplacianL_def (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L : ℕ) :
    laplacianL θ hθ L =
      ∑ k ∈ (natPrefix L).attach, (1 - shiftOpL θ hθ L k.1 k.2) := rfl

/-- The discrete Laplacian `\Delta_L` is symmetric on `\mathfrak{h}_L`. -/
theorem isSymmetric_laplacianL (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L : ℕ) :
    (laplacianL θ hθ L :
      ↥(bernoulliSubspace θ hθ L) →ₗ[ℂ] ↥(bernoulliSubspace θ hθ L)).IsSymmetric := by
  intro x y
  rw [laplacianL_def]
  simp only [ContinuousLinearMap.toLinearMap_sum, ContinuousLinearMap.toLinearMap_sub,
    ContinuousLinearMap.toLinearMap_one, LinearMap.sum_apply, LinearMap.sub_apply,
    inner_sum, sum_inner, inner_sub_left, inner_sub_right]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  exact isSymmetric_shiftOpL θ hθ L k.1 k.2 x y

/-- The discrete Laplacian `\Delta_L` equals its Hilbert space adjoint: `\Delta_L^* = \Delta_L`. -/
@[simp]
theorem adjoint_laplacianL (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L : ℕ) :
    ContinuousLinearMap.adjoint (laplacianL θ hθ L) = laplacianL θ hθ L :=
  (isSymmetric_laplacianL θ hθ L).clm_adjoint_eq

/-- The discrete Laplacian `\Delta_L` is self-adjoint on `\mathfrak{h}_L`. -/
theorem isSelfAdjoint_laplacianL (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L : ℕ) :
    IsSelfAdjoint (laplacianL θ hθ L) :=
  adjoint_laplacianL θ hθ L

/-! ### Walsh Sign Characters and Hadamard–Walsh Operators `\widehat{\Xi}^{(L)}_\sigma` -/

/-- The Walsh sign character `\mathcal{E}_\sigma(k) = 2\mathbf{1}_\sigma(k) - 1`, taking value
`1` when `k \in \sigma` and `-1` when `k \notin \sigma`. -/
def signCoeff (σ : Gamma) (k : ℕ) : ℂ :=
  if k ∈ σ then 1 else -1

theorem signCoeff_def (σ : Gamma) (k : ℕ) :
    signCoeff σ k = if k ∈ σ then 1 else -1 := rfl

@[simp]
theorem signCoeff_of_mem {σ : Gamma} {k : ℕ} (hk : k ∈ σ) :
    signCoeff σ k = 1 :=
  ite_eq_left hk

@[simp]
theorem signCoeff_of_notMem {σ : Gamma} {k : ℕ} (hk : k ∉ σ) :
    signCoeff σ k = -1 :=
  ite_eq_right hk

/-- Expression `\mathcal{E}_\sigma(k) = 2\mathbf{1}_\sigma(k) - 1` in terms of the indicator
function of `\sigma`. -/
theorem signCoeff_eq_two_mul_sub_one (σ : Gamma) (k : ℕ) :
    signCoeff σ k = 2 * (if k ∈ σ then (1 : ℂ) else 0) - 1 := by
  by_cases hk : k ∈ σ
  · simp [hk]
    norm_num
  · simp [hk]

/-- Each Walsh sign character satisfies `\mathcal{E}_\sigma(k)^2 = 1`. -/
@[simp]
theorem signCoeff_mul_self (σ : Gamma) (k : ℕ) :
    signCoeff σ k * signCoeff σ k = 1 := by
  by_cases hk : k ∈ σ <;> simp [hk]

private lemma star_signCoeff (σ : Gamma) (k : ℕ) :
    star (signCoeff σ k) = signCoeff σ k := by
  by_cases hk : k ∈ σ <;> simp [hk]

/-- Product identity `\prod_{k \in \gamma} \mathcal{E}_\sigma(k) =`
`(-1)^{\#(\gamma \setminus \sigma)}` for finite subsets `\sigma, \gamma \in \Gamma`. -/
theorem prod_signCoeff_eq_neg_one_pow (σ γ : Gamma) :
    ∏ k ∈ γ, signCoeff σ k = (-1 : ℂ) ^ (γ \ σ).card := by
  induction γ using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ih]
    by_cases haσ : a ∈ σ
    · rw [signCoeff_of_mem haσ, Finset.insert_sdiff_of_mem s haσ, one_mul]
    · have ha_sdiff : a ∉ s \ σ := fun h ↦ ha (Finset.sdiff_subset h)
      rw [signCoeff_of_notMem haσ, Finset.insert_sdiff_of_notMem s haσ,
        Finset.card_insert_of_notMem ha_sdiff, pow_succ']

/-- The Hadamard–Walsh operator
`\widehat{\Xi}^{(L)}_\sigma = \prod_{k=0}^L (I + \mathcal{E}_\sigma(k)\Xi_k)` on
`\mathfrak{h}_L`. -/
noncomputable def hatShiftOpL (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L : ℕ)
    (σ : Gamma) :
    ↥(bernoulliSubspace θ hθ L) →L[ℂ] ↥(bernoulliSubspace θ hθ L) :=
  (natPrefix L).attach.noncommProd
    (fun k ↦ 1 + signCoeff σ k.1 • shiftOpL θ hθ L k.1 k.2)
    (fun j _ k _ _ ↦ by
      change (1 + signCoeff σ j.1 • shiftOpL θ hθ L j.1 j.2) *
          (1 + signCoeff σ k.1 • shiftOpL θ hθ L k.1 k.2) =
        (1 + signCoeff σ k.1 • shiftOpL θ hθ L k.1 k.2) *
          (1 + signCoeff σ j.1 • shiftOpL θ hθ L j.1 j.2)
      simp only [add_mul, mul_add, one_mul, mul_one, Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm, smul_add, smul_smul]
      rw [shiftOpL_comm θ hθ L j.1 k.1 j.2 k.2, mul_comm (signCoeff σ j.1) (signCoeff σ k.1)]
      abel_nf)

theorem hatShiftOpL_def (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L : ℕ) (σ : Gamma) :
    hatShiftOpL θ hθ L σ =
      (natPrefix L).attach.noncommProd
        (fun k ↦ 1 + signCoeff σ k.1 • shiftOpL θ hθ L k.1 k.2)
        (fun j _ k _ _ ↦ by
          change (1 + signCoeff σ j.1 • shiftOpL θ hθ L j.1 j.2) *
              (1 + signCoeff σ k.1 • shiftOpL θ hθ L k.1 k.2) =
            (1 + signCoeff σ k.1 • shiftOpL θ hθ L k.1 k.2) *
              (1 + signCoeff σ j.1 • shiftOpL θ hθ L j.1 j.2)
          simp only [add_mul, mul_add, one_mul, mul_one, Algebra.smul_mul_assoc,
            Algebra.mul_smul_comm, smul_add, smul_smul]
          rw [shiftOpL_comm θ hθ L j.1 k.1 j.2 k.2,
            mul_comm (signCoeff σ j.1) (signCoeff σ k.1)]
          abel_nf) :=
  rfl

private noncomputable def hatFactor (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1)
    (L : ℕ) (σ : Gamma) (k : ℕ) :
    ↥(bernoulliSubspace θ hθ L) →L[ℂ] ↥(bernoulliSubspace θ hθ L) :=
  if hk : k ∈ natPrefix L then 1 + signCoeff σ k • shiftOpL θ hθ L k hk else 1

private lemma hatFactor_comm (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1)
    (L : ℕ) (σ τ : Gamma) (j k : ℕ) :
    hatFactor θ hθ L σ j * hatFactor θ hθ L τ k =
      hatFactor θ hθ L τ k * hatFactor θ hθ L σ j := by
  by_cases hj : j ∈ natPrefix L <;> by_cases hk : k ∈ natPrefix L
  · simp only [hatFactor, dite_eq_left hj, dite_eq_left hk, add_mul, mul_add, one_mul, mul_one,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_add, smul_smul]
    rw [shiftOpL_comm θ hθ L j k hj hk, mul_comm (signCoeff σ j) (signCoeff τ k)]
    abel_nf
  · simp [hatFactor, hj, hk]
  · simp [hatFactor, hj, hk]
  · simp [hatFactor, hj, hk]

private lemma isSelfAdjoint_hatFactor (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1)
    (L : ℕ) (σ : Gamma) (k : ℕ) :
    IsSelfAdjoint (hatFactor θ hθ L σ k) := by
  by_cases hk : k ∈ natPrefix L
  · rw [hatFactor, dite_eq_left hk, IsSelfAdjoint, star_add, star_one, star_smul,
      star_signCoeff, ContinuousLinearMap.star_eq_adjoint, adjoint_shiftOpL]
  · rw [hatFactor, dite_eq_right hk]
    exact IsSelfAdjoint.one _

private lemma hatFactor_mul_self (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1)
    (L : ℕ) (σ : Gamma) {k : ℕ} (hk : k ∈ natPrefix L) :
    hatFactor θ hθ L σ k * hatFactor θ hθ L σ k = (2 : ℂ) • hatFactor θ hθ L σ k := by
  rw [hatFactor, dite_eq_left hk]
  calc
    (1 + signCoeff σ k • shiftOpL θ hθ L k hk) *
        (1 + signCoeff σ k • shiftOpL θ hθ L k hk)
      = 1 + signCoeff σ k • shiftOpL θ hθ L k hk +
          signCoeff σ k • shiftOpL θ hθ L k hk +
          (signCoeff σ k * signCoeff σ k) •
            (shiftOpL θ hθ L k hk * shiftOpL θ hθ L k hk) := by
        simp only [add_mul, mul_add, one_mul, mul_one, Algebra.smul_mul_assoc,
          Algebra.mul_smul_comm, smul_add, smul_smul]
        abel_nf
    _ = (1 + signCoeff σ k • shiftOpL θ hθ L k hk) +
          (1 + signCoeff σ k • shiftOpL θ hθ L k hk) := by
        rw [signCoeff_mul_self, shiftOpL_mul_self, one_smul]
        abel_nf
    _ = (2 : ℂ) • (1 + signCoeff σ k • shiftOpL θ hθ L k hk) :=
        (two_smul ℂ _).symm

private lemma hatFactor_mul_eq_zero (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1)
    (L : ℕ) {σ τ : Gamma} {k : ℕ} (hk : k ∈ natPrefix L)
    (hne : signCoeff σ k ≠ signCoeff τ k) :
    hatFactor θ hθ L σ k * hatFactor θ hθ L τ k = 0 := by
  rw [hatFactor, dite_eq_left hk, hatFactor, dite_eq_left hk]
  have hsum : signCoeff σ k + signCoeff τ k = 0 := by
    by_cases h1 : k ∈ σ <;> by_cases h2 : k ∈ τ <;> simp_all
  have hprod : signCoeff σ k * signCoeff τ k = -1 := by
    by_cases h1 : k ∈ σ <;> by_cases h2 : k ∈ τ <;> simp_all
  calc
    (1 + signCoeff σ k • shiftOpL θ hθ L k hk) *
        (1 + signCoeff τ k • shiftOpL θ hθ L k hk)
      = 1 + (signCoeff σ k + signCoeff τ k) • shiftOpL θ hθ L k hk +
          (signCoeff σ k * signCoeff τ k) •
            (shiftOpL θ hθ L k hk * shiftOpL θ hθ L k hk) := by
        simp only [add_mul, mul_add, one_mul, mul_one, Algebra.smul_mul_assoc,
          Algebra.mul_smul_comm, smul_add, smul_smul, add_smul]
        rw [mul_comm (signCoeff τ k) (signCoeff σ k)]
        abel_nf
    _ = 0 := by
        rw [hsum, zero_smul, add_zero, hprod, shiftOpL_mul_self, neg_smul, one_smul,
          add_neg_cancel]

private noncomputable def partialHatShiftOpL (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1)
    (L : ℕ) (σ : Gamma) (s : Finset ℕ) :
    ↥(bernoulliSubspace θ hθ L) →L[ℂ] ↥(bernoulliSubspace θ hθ L) :=
  s.noncommProd (hatFactor θ hθ L σ) (fun j _ k _ _ ↦ hatFactor_comm θ hθ L σ σ j k)

private lemma hatShiftOpL_eq_partial (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1)
    (L : ℕ) (σ : Gamma) :
    hatShiftOpL θ hθ L σ = partialHatShiftOpL θ hθ L σ (natPrefix L) := by
  have hmap :
      (natPrefix L).attach.1.map (fun k ↦ hatFactor θ hθ L σ k.1) =
        (natPrefix L).1.map (hatFactor θ hθ L σ) := by
    change (natPrefix L).1.attach.map ((hatFactor θ hθ L σ) ∘ Subtype.val) =
      (natPrefix L).1.map (hatFactor θ hθ L σ)
    rw [← Multiset.map_map, Multiset.attach_map_val]
  have hcongr :
      hatShiftOpL θ hθ L σ =
        (natPrefix L).attach.noncommProd (fun k ↦ hatFactor θ hθ L σ k.1)
          (fun j _ k _ _ ↦ hatFactor_comm θ hθ L σ σ j.1 k.1) :=
    Finset.noncommProd_congr rfl (fun k _ ↦ by simp [hatFactor, k.2]) _
  rw [hcongr, partialHatShiftOpL]
  simp_rw [Finset.noncommProd, hmap]

private lemma partialHatShiftOpL_empty (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1)
    (L : ℕ) (σ : Gamma) :
    partialHatShiftOpL θ hθ L σ ∅ = 1 :=
  Finset.noncommProd_empty _ _

private lemma partialHatShiftOpL_insert (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1)
    (L : ℕ) (σ : Gamma) {a : ℕ} {s : Finset ℕ} (ha : a ∉ s) :
    partialHatShiftOpL θ hθ L σ (insert a s) =
      hatFactor θ hθ L σ a * partialHatShiftOpL θ hθ L σ s :=
  Finset.noncommProd_insert_of_notMem s a (hatFactor θ hθ L σ) _ ha

private lemma hatFactor_comm_partial (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1)
    (L : ℕ) (σ τ : Gamma) (a : ℕ) (s : Finset ℕ) :
    hatFactor θ hθ L σ a * partialHatShiftOpL θ hθ L τ s =
      partialHatShiftOpL θ hθ L τ s * hatFactor θ hθ L σ a := by
  induction s using Finset.induction_on with
  | empty => simp [partialHatShiftOpL_empty]
  | insert b t hb ih =>
    rw [partialHatShiftOpL_insert θ hθ L τ hb, ← mul_assoc, hatFactor_comm θ hθ L σ τ a b,
      mul_assoc, ih, ← mul_assoc]

private lemma isSelfAdjoint_partialHatShiftOpL (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1)
    (L : ℕ) (σ : Gamma) (s : Finset ℕ) :
    IsSelfAdjoint (partialHatShiftOpL θ hθ L σ s) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [partialHatShiftOpL_empty]
    exact IsSelfAdjoint.one _
  | insert a t ha ih =>
    rw [partialHatShiftOpL_insert θ hθ L σ ha, IsSelfAdjoint, star_mul,
      (isSelfAdjoint_hatFactor θ hθ L σ a).star_eq, ih.star_eq,
      ← hatFactor_comm_partial θ hθ L σ σ a t]

/-- Each Hadamard–Walsh operator `\widehat{\Xi}^{(L)}_\sigma` is self-adjoint on
`\mathfrak{h}_L`. -/
theorem isSelfAdjoint_hatShiftOpL (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L : ℕ)
    (σ : Gamma) :
    IsSelfAdjoint (hatShiftOpL θ hθ L σ) := by
  rw [hatShiftOpL_eq_partial]
  exact isSelfAdjoint_partialHatShiftOpL θ hθ L σ (natPrefix L)

/-- Each Hadamard–Walsh operator `\widehat{\Xi}^{(L)}_\sigma` equals its adjoint. -/
@[simp]
theorem adjoint_hatShiftOpL (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L : ℕ) (σ : Gamma) :
    ContinuousLinearMap.adjoint (hatShiftOpL θ hθ L σ) = hatShiftOpL θ hθ L σ :=
  (isSelfAdjoint_hatShiftOpL θ hθ L σ).adjoint_eq

/-- Each Hadamard–Walsh operator `\widehat{\Xi}^{(L)}_\sigma` is symmetric on
`\mathfrak{h}_L`. -/
theorem isSymmetric_hatShiftOpL (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L : ℕ)
    (σ : Gamma) :
    (hatShiftOpL θ hθ L σ :
      ↥(bernoulliSubspace θ hθ L) →ₗ[ℂ] ↥(bernoulliSubspace θ hθ L)).IsSymmetric :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (isSelfAdjoint_hatShiftOpL θ hθ L σ)

private lemma partialHatShiftOpL_mul_self (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1)
    (L : ℕ) (σ : Gamma) {s : Finset ℕ} (hs : s ⊆ natPrefix L) :
    partialHatShiftOpL θ hθ L σ s * partialHatShiftOpL θ hθ L σ s =
      ((2 : ℂ) ^ s.card) • partialHatShiftOpL θ hθ L σ s := by
  induction s using Finset.induction_on with
  | empty => simp [partialHatShiftOpL_empty]
  | insert a t ha ih =>
    have haL : a ∈ natPrefix L := hs (Finset.mem_insert_self a t)
    have ht : t ⊆ natPrefix L := (Finset.subset_insert a t).trans hs
    rw [partialHatShiftOpL_insert θ hθ L σ ha, Finset.card_insert_of_notMem ha]
    set F := hatFactor θ hθ L σ a
    set P := partialHatShiftOpL θ hθ L σ t
    calc
      (F * P) * (F * P)
        = ((F * P) * F) * P := by rw [← mul_assoc (F * P) F P]
      _ = (F * (P * F)) * P := by rw [mul_assoc F P F]
      _ = (F * (F * P)) * P := by rw [hatFactor_comm_partial θ hθ L σ σ a t]
      _ = (F * F) * (P * P) := by rw [← mul_assoc F F P, mul_assoc (F * F) P P]
      _ = ((2 : ℂ) • F) * (((2 : ℂ) ^ t.card) • P) := by
          rw [hatFactor_mul_self θ hθ L σ haL, ih ht]
      _ = ((2 : ℂ) ^ (t.card + 1)) • (F * P) := by
          rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, pow_succ']

/-- Each Hadamard–Walsh operator satisfies
`(\widehat{\Xi}^{(L)}_\sigma)^2 = 2^{L+1}\widehat{\Xi}^{(L)}_\sigma`. -/
theorem hatShiftOpL_mul_self (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L : ℕ) (σ : Gamma) :
    hatShiftOpL θ hθ L σ * hatShiftOpL θ hθ L σ =
      ((2 : ℂ) ^ (L + 1)) • hatShiftOpL θ hθ L σ := by
  rw [hatShiftOpL_eq_partial, partialHatShiftOpL_mul_self θ hθ L σ Finset.Subset.rfl,
    card_natPrefix]

private lemma partialHatShiftOpL_mul_eq_zero (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1)
    (L : ℕ) {σ τ : Gamma} {s : Finset ℕ} {j : ℕ} (hjs : j ∈ s) (hjL : j ∈ natPrefix L)
    (hj_ne : signCoeff σ j ≠ signCoeff τ j) :
    partialHatShiftOpL θ hθ L σ s * partialHatShiftOpL θ hθ L τ s = 0 := by
  induction s using Finset.induction_on with
  | empty => exact False.elim (Finset.notMem_empty j hjs)
  | insert a t ha ih =>
    rw [partialHatShiftOpL_insert θ hθ L σ ha, partialHatShiftOpL_insert θ hθ L τ ha]
    set Fσ := hatFactor θ hθ L σ a
    set Fτ := hatFactor θ hθ L τ a
    set Pσ := partialHatShiftOpL θ hθ L σ t
    set Pτ := partialHatShiftOpL θ hθ L τ t
    have hmul : (Fσ * Pσ) * (Fτ * Pτ) = (Fσ * Fτ) * (Pσ * Pτ) := by
      calc
        (Fσ * Pσ) * (Fτ * Pτ)
          = ((Fσ * Pσ) * Fτ) * Pτ := by rw [← mul_assoc (Fσ * Pσ) Fτ Pτ]
        _ = (Fσ * (Pσ * Fτ)) * Pτ := by rw [mul_assoc Fσ Pσ Fτ]
        _ = (Fσ * (Fτ * Pσ)) * Pτ := by rw [hatFactor_comm_partial θ hθ L τ σ a t]
        _ = (Fσ * Fτ) * (Pσ * Pτ) := by rw [← mul_assoc Fσ Fτ Pσ, mul_assoc (Fσ * Fτ) Pσ Pτ]
    rw [hmul]
    rcases Finset.mem_insert.mp hjs with rfl | hjt
    · rw [hatFactor_mul_eq_zero θ hθ L hjL hj_ne, zero_mul]
    · rw [ih hjt, mul_zero]

/-- Distinct subsets `\sigma \neq \tau` in `\Gamma_L` yield orthogonal Hadamard–Walsh operators:
`\widehat{\Xi}^{(L)}_\sigma \widehat{\Xi}^{(L)}_\tau = 0`. -/
theorem hatShiftOpL_mul_of_ne (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L : ℕ)
    {σ τ : Gamma} (hσ : σ ∈ GammaL L) (hτ : τ ∈ GammaL L) (hne : σ ≠ τ) :
    hatShiftOpL θ hθ L σ * hatShiftOpL θ hθ L τ = 0 := by
  have hne_sd : σ ∆ τ ≠ ∅ := by
    intro h
    exact hne (Finset.symmDiff_eq_empty.mp h)
  obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hne_sd
  have hjL : j ∈ natPrefix L := (mem_GammaL_iff L (σ ∆ τ)).mp (symmDiff_mem_GammaL hσ hτ) hj
  have hj_ne : signCoeff σ j ≠ signCoeff τ j := by
    rcases Finset.mem_symmDiff.mp hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [signCoeff_of_mem h1, signCoeff_of_notMem h2]
      norm_num
    · rw [signCoeff_of_notMem h2, signCoeff_of_mem h1]
      norm_num
  rw [hatShiftOpL_eq_partial, hatShiftOpL_eq_partial]
  exact partialHatShiftOpL_mul_eq_zero θ hθ L hjL hjL hj_ne

/-- Multiplicative table for Hadamard–Walsh operators on `\Gamma_L`:
`\widehat{\Xi}^{(L)}_\sigma \widehat{\Xi}^{(L)}_\tau =`
`\delta_{\sigma,\tau} 2^{L+1}\widehat{\Xi}^{(L)}_\sigma`. -/
theorem hatShiftOpL_mul (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L : ℕ)
    {σ τ : Gamma} (hσ : σ ∈ GammaL L) (hτ : τ ∈ GammaL L) :
    hatShiftOpL θ hθ L σ * hatShiftOpL θ hθ L τ =
      if σ = τ then ((2 : ℂ) ^ (L + 1)) • hatShiftOpL θ hθ L σ else 0 := by
  by_cases h : σ = τ
  · subst h
    rw [ite_eq_left rfl, hatShiftOpL_mul_self]
  · rw [ite_eq_right h, hatShiftOpL_mul_of_ne θ hθ L hσ hτ h]

/-! ### Dual Walsh Orthonormal Basis `\{\widehat{Z}^{(L)}_\sigma \mid \sigma \in \Gamma_L\}` -/

/-- The dual Walsh basis vector
`\widehat{Z}^{(L)}_\sigma = \frac{1}{\sqrt{2^{L+1}}} \sum_{\gamma \in \Gamma_L}`
`(-1)^{\#(\gamma \setminus \sigma)} Z_\gamma` in `\mathfrak{h}_L`. -/
noncomputable def hatWalshVec (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L : ℕ)
    (σ : Gamma) : ↥(bernoulliSubspace θ hθ L) :=
  (((Real.sqrt ((2 : ℝ) ^ (L + 1)) : ℝ) : ℂ)⁻¹) •
    ∑ γ ∈ GammaL L, ((-1 : ℂ) ^ (γ \ σ).card) • zVecL θ hθ L γ

theorem hatWalshVec_def (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L : ℕ) (σ : Gamma) :
    hatWalshVec θ hθ L σ =
      (((Real.sqrt ((2 : ℝ) ^ (L + 1)) : ℝ) : ℂ)⁻¹) •
        ∑ γ ∈ GammaL L, ((-1 : ℂ) ^ (γ \ σ).card) • zVecL θ hθ L γ := rfl

private lemma partialHatShiftOpL_apply_empty (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1)
    (L : ℕ) (σ : Gamma) {s : Finset ℕ} (hs : s ⊆ natPrefix L) :
    partialHatShiftOpL θ hθ L σ s (zVecL θ hθ L ∅) =
      ∑ γ ∈ s.powerset, (∏ k ∈ γ, signCoeff σ k) • zVecL θ hθ L γ := by
  induction s using Finset.induction_on with
  | empty =>
    rw [partialHatShiftOpL_empty]
    simp
  | insert a t ha ih =>
    have haL : a ∈ natPrefix L := hs (Finset.mem_insert_self a t)
    have ht : t ⊆ natPrefix L := (Finset.subset_insert a t).trans hs
    rw [partialHatShiftOpL_insert θ hθ L σ ha]
    change hatFactor θ hθ L σ a (partialHatShiftOpL θ hθ L σ t (zVecL θ hθ L ∅)) = _
    rw [ih ht, hatFactor, dite_eq_left haL]
    simp only [add_apply, one_apply_eq_self, smul_apply, map_sum, map_smul, smul_add]
    have hdisj : Disjoint t.powerset (t.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro γ hγ1 hγ2
      rw [Finset.mem_powerset] at hγ1
      rw [Finset.mem_image] at hγ2
      obtain ⟨δ, _, rfl⟩ := hγ2
      exact ha (hγ1 (Finset.mem_insert_self a δ))
    have hinj : Set.InjOn (insert a) (t.powerset : Set Gamma) := by
      intro δ₁ hδ₁ δ₂ hδ₂ hEq
      have h1 : a ∉ δ₁ := fun h ↦ ha (Finset.mem_powerset.mp hδ₁ h)
      have h2 : a ∉ δ₂ := fun h ↦ ha (Finset.mem_powerset.mp hδ₂ h)
      rw [← Finset.erase_insert h1, hEq, Finset.erase_insert h2]
    rw [Finset.sum_add_distrib, Finset.powerset_insert, Finset.sum_union hdisj]
    refine congrArg
      (HAdd.hAdd (∑ γ ∈ t.powerset, (∏ k ∈ γ, signCoeff σ k) • zVecL θ hθ L γ)) ?_
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun γ hγ ↦ ?_
    have hγt : γ ⊆ t := Finset.mem_powerset.mp hγ
    have haγ : a ∉ γ := fun h ↦ ha (hγt h)
    have hγL : γ ∈ GammaL L := (mem_GammaL_iff L γ).mpr (hγt.trans ht)
    rw [shiftOpL_zVecL_ite θ hθ L a haL hγL, ite_eq_right haγ, smul_smul,
      mul_comm (∏ k ∈ γ, signCoeff σ k) (signCoeff σ a), Finset.prod_insert haγ]

private lemma sqrt_two_pow_ne_zero (L : ℕ) :
    ((Real.sqrt ((2 : ℝ) ^ (L + 1)) : ℝ) : ℂ) ≠ 0 := by
  rw [Complex.ofReal_ne_zero]
  exact Real.sqrt_ne_zero'.mpr (by positivity)

/-- Action of `\widehat{\Xi}^{(L)}_\sigma` on the vacuum basis vector `Z_\emptyset`:
`\widehat{\Xi}^{(L)}_\sigma Z_\emptyset = \sqrt{2^{L+1}}\,\widehat{Z}^{(L)}_\sigma`. -/
theorem hatShiftOpL_apply_empty (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L : ℕ)
    (σ : Gamma) :
    hatShiftOpL θ hθ L σ (zVecL θ hθ L ∅) =
      ((Real.sqrt ((2 : ℝ) ^ (L + 1)) : ℝ) : ℂ) • hatWalshVec θ hθ L σ := by
  rw [hatShiftOpL_eq_partial, partialHatShiftOpL_apply_empty θ hθ L σ Finset.Subset.rfl,
    ← GammaL_def, hatWalshVec_def, smul_smul, mul_inv_cancel₀ (sqrt_two_pow_ne_zero L), one_smul]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [prod_signCoeff_eq_neg_one_pow]

/-- Orthonormality relation
`\langle \widehat{Z}^{(L)}_\sigma, \widehat{Z}^{(L)}_\tau \rangle = \delta_{\sigma,\tau}` in
`\mathfrak{h}_L` for `\sigma, \tau \in \Gamma_L`. -/
theorem inner_hatWalshVec (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L : ℕ)
    {σ τ : Gamma} (hσ : σ ∈ GammaL L) (hτ : τ ∈ GammaL L) :
    inner ℂ (hatWalshVec θ hθ L σ) (hatWalshVec θ hθ L τ) = if σ = τ then 1 else 0 := by
  set r : ℂ := ((Real.sqrt ((2 : ℝ) ^ (L + 1)) : ℝ) : ℂ)
  have hr : r ≠ 0 := sqrt_two_pow_ne_zero L
  have hvec : ∀ γ : Gamma,
      hatWalshVec θ hθ L γ = r⁻¹ • hatShiftOpL θ hθ L γ (zVecL θ hθ L ∅) := by
    intro γ
    rw [hatShiftOpL_apply_empty, smul_smul, inv_mul_cancel₀ hr, one_smul]
  have hstar : starRingEnd ℂ r⁻¹ = r⁻¹ := by
    simp only [r, ← Complex.ofReal_inv, Complex.conj_ofReal]
  rw [hvec σ, hvec τ, inner_smul_left, inner_smul_right, hstar]
  have hsymm :
      inner ℂ (hatShiftOpL θ hθ L σ (zVecL θ hθ L ∅))
          (hatShiftOpL θ hθ L τ (zVecL θ hθ L ∅)) =
        inner ℂ (zVecL θ hθ L ∅)
          ((hatShiftOpL θ hθ L σ * hatShiftOpL θ hθ L τ) (zVecL θ hθ L ∅)) := by
    change inner ℂ (hatShiftOpL θ hθ L σ (zVecL θ hθ L ∅))
        (hatShiftOpL θ hθ L τ (zVecL θ hθ L ∅)) =
      inner ℂ (zVecL θ hθ L ∅)
        (hatShiftOpL θ hθ L σ (hatShiftOpL θ hθ L τ (zVecL θ hθ L ∅)))
    exact isSymmetric_hatShiftOpL θ hθ L σ (zVecL θ hθ L ∅)
      (hatShiftOpL θ hθ L τ (zVecL θ hθ L ∅))
  rw [hsymm, hatShiftOpL_mul θ hθ L hσ hτ]
  by_cases h : σ = τ
  · subst h
    rw [ite_eq_left rfl, ite_eq_left rfl, smul_apply, hatShiftOpL_apply_empty, hatWalshVec_def]
    change r⁻¹ * (r⁻¹ * inner ℂ (zVecL θ hθ L ∅)
        (((2 : ℂ) ^ (L + 1)) • (r • (r⁻¹ •
          ∑ γ ∈ GammaL L, ((-1 : ℂ) ^ (γ \ σ).card) • zVecL θ hθ L γ)))) = 1
    rw [smul_smul r r⁻¹, mul_inv_cancel₀ hr, one_smul, inner_smul_right, inner_sum]
    simp_rw [inner_smul_right]
    have hsum :
        (∑ γ ∈ GammaL L, ((-1 : ℂ) ^ (γ \ σ).card) *
          inner ℂ (zVecL θ hθ L ∅) (zVecL θ hθ L γ)) = 1 := by
      rw [Finset.sum_eq_single_of_mem ∅ (empty_mem_GammaL L)]
      · rw [Finset.empty_sdiff, Finset.card_empty, pow_zero, one_mul,
          inner_zVecL θ hθ (empty_mem_GammaL L) (empty_mem_GammaL L), ite_eq_left rfl]
      · intro γ hγ hne
        rw [inner_zVecL θ hθ (empty_mem_GammaL L) hγ, ite_eq_right hne.symm, mul_zero]
    rw [hsum, mul_one]
    have hr2 : r * r = (2 : ℂ) ^ (L + 1) := by
      have hreal : Real.sqrt ((2 : ℝ) ^ (L + 1)) * Real.sqrt ((2 : ℝ) ^ (L + 1)) =
          (2 : ℝ) ^ (L + 1) := Real.mul_self_sqrt (by positivity)
      change ((Real.sqrt ((2 : ℝ) ^ (L + 1)) : ℝ) : ℂ) *
        ((Real.sqrt ((2 : ℝ) ^ (L + 1)) : ℝ) : ℂ) = (2 : ℂ) ^ (L + 1)
      rw [← Complex.ofReal_mul, hreal]
      push_cast
      rfl
    rw [← mul_assoc, ← mul_inv, hr2, inv_mul_cancel₀ (pow_ne_zero (L + 1) (by norm_num))]
  · rw [ite_eq_right h, ite_eq_right h, zero_apply, inner_zero_right, mul_zero, mul_zero]

/-- The dual Walsh family `\{\widehat{Z}^{(L)}_\sigma \mid \sigma \in \Gamma_L\}` is orthonormal
in `\mathfrak{h}_L`. -/
theorem orthonormal_hatWalshVec (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L : ℕ) :
    Orthonormal ℂ (fun σ : GammaL L ↦ hatWalshVec θ hθ L σ.1) := by
  rw [orthonormal_iff_ite]
  intro σ τ
  rw [inner_hatWalshVec θ hθ L σ.2 τ.2]
  split_ifs with h1 h2 h2
  · rfl
  · exact False.elim (h2 (Subtype.ext h1))
  · exact False.elim (h1 (congrArg Subtype.val h2))
  · rfl

/-- The dual Walsh orthonormal basis `\{\widehat{Z}^{(L)}_\sigma \mid \sigma \in \Gamma_L\}` of
`\mathfrak{h}_L`. -/
noncomputable def hatWalshBasis (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L : ℕ) :
    OrthonormalBasis ↥(GammaL L) ℂ ↥(bernoulliSubspace θ hθ L) :=
  OrthonormalBasis.mk (orthonormal_hatWalshVec θ hθ L) (by
    let _ : Nonempty ↥(GammaL L) := ⟨⟨∅, empty_mem_GammaL L⟩⟩
    have hli : LinearIndependent ℂ (fun σ : GammaL L ↦ hatWalshVec θ hθ L σ.1) :=
      (orthonormal_hatWalshVec θ hθ L).linearIndependent
    have hcard : Fintype.card ↥(GammaL L) =
        Module.finrank ℂ ↥(bernoulliSubspace θ hθ L) := by
      rw [Fintype.card_coe, card_GammaL, finrank_bernoulliSubspace]
    exact (hli.span_eq_top_of_card_eq_finrank hcard).ge)

@[simp]
theorem hatWalshBasis_apply (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L : ℕ)
    (σ : GammaL L) :
    hatWalshBasis θ hθ L σ = hatWalshVec θ hθ L σ.1 := by
  rw [hatWalshBasis, OrthonormalBasis.coe_mk]

/-! ### Eigenvalue Action of `\Xi_k` and Diagonalization of `\Delta_L` -/

/-- Each restricted shift operator `\Xi_k` (`k \in \mathbb{N}_L`) acts diagonally on the dual
Walsh basis: `\Xi_k \widehat{Z}^{(L)}_\sigma = \mathcal{E}_\sigma(k) \widehat{Z}^{(L)}_\sigma`. -/
theorem shiftOpL_hatWalshVec (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L k : ℕ)
    (hk : k ∈ natPrefix L) (σ : Gamma) :
    shiftOpL θ hθ L k hk (hatWalshVec θ hθ L σ) =
      signCoeff σ k • hatWalshVec θ hθ L σ := by
  set r : ℂ := ((Real.sqrt ((2 : ℝ) ^ (L + 1)) : ℝ) : ℂ)
  have hr : r ≠ 0 := sqrt_two_pow_ne_zero L
  have hfactor :
      shiftOpL θ hθ L k hk * hatFactor θ hθ L σ k =
        signCoeff σ k • hatFactor θ hθ L σ k := by
    rw [hatFactor, dite_eq_left hk]
    simp only [mul_add, mul_one, Algebra.mul_smul_comm, shiftOpL_mul_self, smul_add, smul_smul,
      signCoeff_mul_self, one_smul]
    rw [add_comm]
  have hop :
      shiftOpL θ hθ L k hk * hatShiftOpL θ hθ L σ =
        signCoeff σ k • hatShiftOpL θ hθ L σ := by
    rw [hatShiftOpL_eq_partial, ← Finset.insert_erase hk,
      partialHatShiftOpL_insert θ hθ L σ (Finset.notMem_erase k (natPrefix L)),
      ← mul_assoc, hfactor, Algebra.smul_mul_assoc]
  have happly := DFunLike.congr_fun hop (zVecL θ hθ L ∅)
  change shiftOpL θ hθ L k hk (hatShiftOpL θ hθ L σ (zVecL θ hθ L ∅)) =
    signCoeff σ k • hatShiftOpL θ hθ L σ (zVecL θ hθ L ∅) at happly
  rw [hatShiftOpL_apply_empty, map_smul] at happly
  have hfin := congrArg (fun v : ↥(bernoulliSubspace θ hθ L) ↦ r⁻¹ • v) happly
  change r⁻¹ • (r • shiftOpL θ hθ L k hk (hatWalshVec θ hθ L σ)) =
    r⁻¹ • (signCoeff σ k • (r • hatWalshVec θ hθ L σ)) at hfin
  rw [smul_smul, inv_mul_cancel₀ hr, one_smul, smul_smul, smul_smul, mul_comm r⁻¹ (signCoeff σ k),
    mul_assoc, inv_mul_cancel₀ hr, mul_one] at hfin
  exact hfin

/-- Each dual Walsh basis vector `\widehat{Z}^{(L)}_\sigma` (`\sigma \in \Gamma_L`) is an
eigenvector of `\Delta_L` with eigenvalue `2(L + 1 - \#(\sigma))`. -/
theorem laplacianL_hatWalshVec (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L : ℕ)
    {σ : Gamma} (hσ : σ ∈ GammaL L) :
    laplacianL θ hθ L (hatWalshVec θ hθ L σ) =
      ((2 * (L + 1 - σ.card) : ℕ) : ℂ) • hatWalshVec θ hθ L σ := by
  rw [laplacianL_def]
  simp only [sum_apply, sub_apply, one_apply_eq_self]
  have hterm : ∀ k ∈ (natPrefix L).attach,
      hatWalshVec θ hθ L σ - shiftOpL θ hθ L k.1 k.2 (hatWalshVec θ hθ L σ) =
        (1 - signCoeff σ k.1) • hatWalshVec θ hθ L σ := by
    intro k _
    rw [shiftOpL_hatWalshVec θ hθ L k.1 k.2 σ, sub_smul, one_smul]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul]
  congr 1
  have hattach :
      (∑ k ∈ (natPrefix L).attach, (1 - signCoeff σ k.1)) =
        ∑ k ∈ natPrefix L, (1 - signCoeff σ k) :=
    Finset.sum_attach (natPrefix L) (fun k ↦ 1 - signCoeff σ k)
  rw [hattach]
  have hite : ∀ k ∈ natPrefix L,
      (1 : ℂ) - signCoeff σ k = if k ∈ natPrefix L \ σ then 2 else 0 := by
    intro k hkL
    by_cases hkσ : k ∈ σ <;> simp [hkL, hkσ]
    norm_num
  have hle : σ.card ≤ L + 1 := by
    rw [← card_natPrefix L]
    exact Finset.card_le_card ((mem_GammaL_iff L σ).mp hσ)
  calc
    (∑ k ∈ natPrefix L, (1 - signCoeff σ k))
      = ∑ k ∈ natPrefix L, (if k ∈ natPrefix L \ σ then (2 : ℂ) else 0) :=
        Finset.sum_congr rfl hite
    _ = ((natPrefix L \ σ).card : ℂ) * 2 := by
        rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr Finset.sdiff_subset,
          Finset.sum_const, nsmul_eq_mul]
    _ = ((2 * (L + 1 - σ.card) : ℕ) : ℂ) := by
        rw [Finset.card_sdiff_of_subset ((mem_GammaL_iff L σ).mp hσ), card_natPrefix,
          Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hle, Nat.cast_add, Nat.cast_one]
        ring

private lemma sum_inner_hatWalshVec (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L : ℕ)
    (ξ : ↥(bernoulliSubspace θ hθ L)) :
    (∑ σ : GammaL L, inner ℂ (hatWalshVec θ hθ L σ.1) ξ • hatWalshVec θ hθ L σ.1) = ξ := by
  have h := (hatWalshBasis θ hθ L).sum_repr ξ
  simp only [hatWalshBasis_apply] at h
  have hcoeff : ∀ σ : GammaL L,
      ((hatWalshBasis θ hθ L).repr ξ).ofLp σ = inner ℂ (hatWalshVec θ hθ L σ.1) ξ := by
    intro σ
    rw [← hatWalshBasis_apply θ hθ L σ, ← (hatWalshBasis θ hθ L).repr_apply_apply ξ σ]
  simp_rw [hcoeff] at h
  exact h

/-- Diagonal Dirac representation of `\Delta_L`:
`\Delta_L = \sum_{\sigma \in \Gamma_L} 2(L + 1 - \#(\sigma))`
`|\widehat{Z}^{(L)}_\sigma\rangle\langle\widehat{Z}^{(L)}_\sigma|`. -/
theorem laplacianL_eq_sum_dirac (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L : ℕ) :
    laplacianL θ hθ L =
      ∑ σ : GammaL L,
        ((2 * (L + 1 - σ.1.card) : ℕ) : ℂ) •
          ((innerSL ℂ (hatWalshVec θ hθ L σ.1)).smulRight (hatWalshVec θ hθ L σ.1)) := by
  refine ContinuousLinearMap.ext fun ξ ↦ ?_
  conv_lhs => rw [← sum_inner_hatWalshVec θ hθ L ξ]
  simp only [map_sum, map_smul, sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [laplacianL_hatWalshVec θ hθ L σ.2, smul_smul, smul_smul, mul_comm]
  rfl

/-! ### Spectrum and Eigenspace Decomposition (with Erratum Counterexamples) -/

private lemma hatWalshVec_ne_zero (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L : ℕ)
    {σ : Gamma} (hσ : σ ∈ GammaL L) :
    hatWalshVec θ hθ L σ ≠ 0 := by
  intro hzero
  have hinn := inner_hatWalshVec θ hθ L hσ hσ
  rw [hzero, inner_zero_left, ite_eq_left rfl] at hinn
  exact zero_ne_one hinn

private lemma mem_spectrum_of_eigenvector {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →L[ℂ] E) {μ : ℂ} {v : E} (hv : v ≠ 0) (heig : T v = μ • v) :
    μ ∈ spectrum ℂ T := by
  rw [spectrum.mem_iff]
  rintro ⟨u, hu⟩
  have huv : (u : E →L[ℂ] E) v = 0 := by
    rw [hu, sub_apply, ContinuousLinearMap.algebraMap_apply]
    change μ • v - T v = 0
    rw [heig, sub_self]
  have h1 : ((u⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) ((u : E →L[ℂ] E) v) = v := by
    change ((u⁻¹ * u : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) v = v
    simp
  rw [huv, map_zero] at h1
  exact hv h1.symm

private lemma dirac_mul_dirac (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L : ℕ)
    (σ τ : GammaL L) :
    ((innerSL ℂ (hatWalshVec θ hθ L σ.1)).smulRight (hatWalshVec θ hθ L σ.1)) *
        ((innerSL ℂ (hatWalshVec θ hθ L τ.1)).smulRight (hatWalshVec θ hθ L τ.1)) =
      if σ = τ then
        (innerSL ℂ (hatWalshVec θ hθ L σ.1)).smulRight (hatWalshVec θ hθ L σ.1)
      else 0 := by
  refine ContinuousLinearMap.ext fun ξ ↦ ?_
  change ((innerSL ℂ (hatWalshVec θ hθ L σ.1)).smulRight (hatWalshVec θ hθ L σ.1))
      (((innerSL ℂ (hatWalshVec θ hθ L τ.1)).smulRight (hatWalshVec θ hθ L τ.1)) ξ) = _
  rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smulRight_apply]
  change inner ℂ (hatWalshVec θ hθ L σ.1)
      (inner ℂ (hatWalshVec θ hθ L τ.1) ξ • hatWalshVec θ hθ L τ.1) •
      hatWalshVec θ hθ L σ.1 = _
  rw [inner_smul_right, inner_hatWalshVec θ hθ L σ.2 τ.2]
  by_cases h : σ = τ
  · subst h
    rw [ite_eq_left rfl, ite_eq_left rfl, mul_one]
    rfl
  · have hval : (σ : Gamma) ≠ (τ : Gamma) := fun hv ↦ h (Subtype.ext hv)
    rw [ite_eq_right hval, ite_eq_right h, mul_zero, zero_smul, zero_apply]

private lemma one_eq_sum_dirac (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L : ℕ) :
    (1 : ↥(bernoulliSubspace θ hθ L) →L[ℂ] ↥(bernoulliSubspace θ hθ L)) =
      ∑ σ : GammaL L,
        (innerSL ℂ (hatWalshVec θ hθ L σ.1)).smulRight (hatWalshVec θ hθ L σ.1) := by
  refine ContinuousLinearMap.ext fun ξ ↦ ?_
  conv_lhs => rw [one_apply_eq_self, ← sum_inner_hatWalshVec θ hθ L ξ]
  rw [sum_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rfl

/-- Repaired spectral theorem for `\Delta_L`:
`\mathrm{Spec}(\Delta_L) = \{2k \mid k \in \mathbb{N}_{L+1}\}`, including `2(L + 1)` (attained
at `\sigma = \emptyset`). -/
theorem spectrum_laplacianL_eq (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L : ℕ) :
    spectrum ℂ (laplacianL θ hθ L) = {((2 * k : ℕ) : ℂ) | k ∈ natPrefix (L + 1)} := by
  ext μ
  constructor
  · intro hμ
    by_contra hnot
    let eig : GammaL L → ℂ := fun σ ↦ ((2 * (L + 1 - σ.1.card) : ℕ) : ℂ)
    have hne : ∀ σ : GammaL L, μ - eig σ ≠ 0 := by
      intro σ heq
      apply hnot
      refine ⟨L + 1 - σ.1.card, (mem_natPrefix_iff (L + 1) _).mpr (Nat.sub_le (L + 1) _), ?_⟩
      exact (sub_eq_zero.mp heq).symm
    let P : GammaL L → ↥(bernoulliSubspace θ hθ L) →L[ℂ] ↥(bernoulliSubspace θ hθ L) :=
      fun σ ↦ (innerSL ℂ (hatWalshVec θ hθ L σ.1)).smulRight (hatWalshVec θ hθ L σ.1)
    let A : ↥(bernoulliSubspace θ hθ L) →L[ℂ] ↥(bernoulliSubspace θ hθ L) :=
      algebraMap ℂ _ μ - laplacianL θ hθ L
    let R : ↥(bernoulliSubspace θ hθ L) →L[ℂ] ↥(bernoulliSubspace θ hθ L) :=
      ∑ σ : GammaL L, (μ - eig σ)⁻¹ • P σ
    have hA_eq : A = ∑ σ : GammaL L, (μ - eig σ) • P σ := by
      rw [show A = μ • 1 - laplacianL θ hθ L from rfl, one_eq_sum_dirac θ hθ L,
        laplacianL_eq_sum_dirac θ hθ L, Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [sub_smul]
    have hAR : A * R = 1 := by
      rw [hA_eq, Finset.sum_mul]
      have hterm : ∀ σ : GammaL L, ((μ - eig σ) • P σ) * R = P σ := by
        intro σ
        rw [Finset.mul_sum]
        have hinner : ∀ τ : GammaL L,
            ((μ - eig σ) • P σ) * ((μ - eig τ)⁻¹ • P τ) = if τ = σ then P τ else 0 := by
          intro τ
          rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, dirac_mul_dirac]
          by_cases h : τ = σ
          · subst h
            rw [ite_eq_left (rfl : τ = τ), mul_inv_cancel₀ (hne τ), one_smul]
          · rw [ite_eq_right (Ne.symm h), ite_eq_right h, smul_zero]
        rw [Finset.sum_congr rfl fun τ _ ↦ hinner τ, Finset.sum_ite_eq' Finset.univ σ P,
          ite_eq_left (Finset.mem_univ σ)]
      rw [Finset.sum_congr rfl fun σ _ ↦ hterm σ, ← one_eq_sum_dirac θ hθ L]
    have hRA : R * A = 1 := by
      rw [hA_eq, Finset.sum_mul]
      have hterm : ∀ σ : GammaL L,
          ((μ - eig σ)⁻¹ • P σ) * (∑ τ : GammaL L, (μ - eig τ) • P τ) = P σ := by
        intro σ
        rw [Finset.mul_sum]
        have hinner : ∀ τ : GammaL L,
            ((μ - eig σ)⁻¹ • P σ) * ((μ - eig τ) • P τ) = if τ = σ then P τ else 0 := by
          intro τ
          rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, dirac_mul_dirac]
          by_cases h : τ = σ
          · subst h
            rw [ite_eq_left (rfl : τ = τ), inv_mul_cancel₀ (hne τ), one_smul]
          · rw [ite_eq_right (Ne.symm h), ite_eq_right h, smul_zero]
        rw [Finset.sum_congr rfl fun τ _ ↦ hinner τ, Finset.sum_ite_eq' Finset.univ σ P,
          ite_eq_left (Finset.mem_univ σ)]
      rw [Finset.sum_congr rfl fun σ _ ↦ hterm σ, ← one_eq_sum_dirac θ hθ L]
    exact (spectrum.mem_iff.mp hμ) ⟨⟨A, R, hAR, hRA⟩, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    have hk_le : k ≤ L + 1 := (mem_natPrefix_iff (L + 1) k).mp hk
    let σ : Gamma := Finset.range (L + 1 - k)
    have hσL : σ ∈ GammaL L := by
      rw [mem_GammaL_iff, natPrefix_def]
      exact Finset.range_mono (Nat.sub_le (L + 1) k)
    have hcard : L + 1 - σ.card = k := by
      rw [Finset.card_range, Nat.sub_sub_self hk_le]
    have heig := laplacianL_hatWalshVec θ hθ L hσL
    rw [hcard] at heig
    exact mem_spectrum_of_eigenvector (laplacianL θ hθ L) (hatWalshVec_ne_zero θ hθ L hσL) heig

/-- Counterexample to the printed spectrum formula: for every `L \ge 0` and every valid
parameter sequence `\theta`, the eigenvalue `2(L + 1)` belongs to `\mathrm{Spec}(\Delta_L)`
but not to `\{2k \mid k \in \mathbb{N}_L\}`. -/
theorem erratum_spectrum_laplacianL_ne (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L : ℕ) :
    ((2 * (L + 1) : ℕ) : ℂ) ∈ spectrum ℂ (laplacianL θ hθ L) ∧
      ((2 * (L + 1) : ℕ) : ℂ) ∉ {((2 * k : ℕ) : ℂ) | k ∈ natPrefix L} ∧
      spectrum ℂ (laplacianL θ hθ L) ≠ {((2 * k : ℕ) : ℂ) | k ∈ natPrefix L} := by
  have hmem : ((2 * (L + 1) : ℕ) : ℂ) ∈ spectrum ℂ (laplacianL θ hθ L) := by
    rw [spectrum_laplacianL_eq]
    exact ⟨L + 1, (mem_natPrefix_iff (L + 1) (L + 1)).mpr le_rfl, rfl⟩
  have hnot : ((2 * (L + 1) : ℕ) : ℂ) ∉ {((2 * k : ℕ) : ℂ) | k ∈ natPrefix L} := by
    rintro ⟨k, hk, heq⟩
    rw [mem_natPrefix_iff] at hk
    exact absurd (Nat.cast_injective heq) (by omega)
  refine ⟨hmem, hnot, fun hEq ↦ hnot (hEq ▸ hmem)⟩

/-- Concrete `L = 0` counterexample to the printed spectrum formula: `2 \in \mathrm{Spec}(\Delta_0)`
whereas `\{2k \mid k \in \mathbb{N}_0\} = \{0\}`. -/
theorem erratum_spectrum_laplacianL_zero (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) :
    (2 : ℂ) ∈ spectrum ℂ (laplacianL θ hθ 0) ∧
      (2 : ℂ) ∉ {((2 * k : ℕ) : ℂ) | k ∈ natPrefix 0} ∧
      spectrum ℂ (laplacianL θ hθ 0) ≠ {((2 * k : ℕ) : ℂ) | k ∈ natPrefix 0} := by
  simpa using erratum_spectrum_laplacianL_ne θ hθ 0

/-- Parameter-free `L = 0` counterexample instantiated on the fair Bernoulli sequence
`\theta_n = 1 / 2`. -/
theorem erratum_spectrum_laplacianL_fair_zero :
    (2 : ℂ) ∈ spectrum ℂ (laplacianL (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ by norm_num) 0) ∧
      (2 : ℂ) ∉ {((2 * k : ℕ) : ℂ) | k ∈ natPrefix 0} ∧
      spectrum ℂ (laplacianL (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ by norm_num) 0) ≠
        {((2 * k : ℕ) : ℂ) | k ∈ natPrefix 0} :=
  erratum_spectrum_laplacianL_zero (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ by norm_num)

/-- Exact eigenspace characterization for `\Delta_L`: for each `k \in \mathbb{N}_{L+1}`, the
eigenspace of `\Delta_L` for eigenvalue `2k` is spanned by
`\{\widehat{Z}^{(L)}_\sigma \mid \sigma \in \Gamma_L,\, \#(\sigma) = L + 1 - k\}`. -/
theorem eigenspace_laplacianL_eq (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L k : ℕ)
    (hk : k ∈ natPrefix (L + 1)) :
    Module.End.eigenspace
        (laplacianL θ hθ L : Module.End ℂ ↥(bernoulliSubspace θ hθ L))
        ((2 * k : ℕ) : ℂ) =
      Submodule.span ℂ
        {hatWalshVec θ hθ L σ | (σ ∈ GammaL L) (_ : σ.card = L + 1 - k)} := by
  have hk_le : k ≤ L + 1 := (mem_natPrefix_iff (L + 1) k).mp hk
  refine le_antisymm ?_ ?_
  · intro ξ hξ
    rw [Module.End.mem_eigenspace_iff] at hξ
    change laplacianL θ hθ L ξ = ((2 * k : ℕ) : ℂ) • ξ at hξ
    have hcoeff : ∀ σ : GammaL L,
        inner ℂ (hatWalshVec θ hθ L σ.1) ξ ≠ 0 → σ.1.card = L + 1 - k := by
      intro σ hc
      have hinn :
          inner ℂ (hatWalshVec θ hθ L σ.1) (laplacianL θ hθ L ξ) =
            inner ℂ (hatWalshVec θ hθ L σ.1) (((2 * k : ℕ) : ℂ) • ξ) :=
        congrArg (inner ℂ (hatWalshVec θ hθ L σ.1)) hξ
      have hsymm := isSymmetric_laplacianL θ hθ L (hatWalshVec θ hθ L σ.1) ξ
      change inner ℂ (laplacianL θ hθ L (hatWalshVec θ hθ L σ.1)) ξ =
        inner ℂ (hatWalshVec θ hθ L σ.1) (laplacianL θ hθ L ξ) at hsymm
      have hlhs :
          inner ℂ (hatWalshVec θ hθ L σ.1) (laplacianL θ hθ L ξ) =
            ((2 * (L + 1 - σ.1.card) : ℕ) : ℂ) * inner ℂ (hatWalshVec θ hθ L σ.1) ξ := by
        rw [← hsymm, laplacianL_hatWalshVec θ hθ L σ.2, inner_smul_left]
        simp only [map_natCast, mul_comm]
      have hrhs :
          inner ℂ (hatWalshVec θ hθ L σ.1) (((2 * k : ℕ) : ℂ) • ξ) =
            ((2 * k : ℕ) : ℂ) * inner ℂ (hatWalshVec θ hθ L σ.1) ξ :=
        inner_smul_right _ _ _
      rw [hlhs, hrhs] at hinn
      have hnat : 2 * (L + 1 - σ.1.card) = 2 * k :=
        Nat.cast_injective (mul_right_cancel₀ hc hinn)
      have hσ_le : σ.1.card ≤ L + 1 := by
        rw [← card_natPrefix L]
        exact Finset.card_le_card ((mem_GammaL_iff L σ.1).mp σ.2)
      omega
    rw [← sum_inner_hatWalshVec θ hθ L ξ]
    refine Submodule.sum_mem _ fun σ _ ↦ ?_
    by_cases hc : inner ℂ (hatWalshVec θ hθ L σ.1) ξ = 0
    · rw [hc, zero_smul]
      exact Submodule.zero_mem _
    · refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact ⟨σ.1, σ.2, hcoeff σ hc, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨σ, hσ, hcard, rfl⟩
    rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff]
    change laplacianL θ hθ L (hatWalshVec θ hθ L σ) = ((2 * k : ℕ) : ℂ) • hatWalshVec θ hθ L σ
    rw [laplacianL_hatWalshVec θ hθ L hσ, hcard, Nat.sub_sub_self hk_le]

end Papers.arxiv_2212_00020
