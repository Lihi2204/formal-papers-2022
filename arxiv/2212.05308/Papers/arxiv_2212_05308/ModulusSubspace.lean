/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fritz Colonius, Alexandre Santana, Juliana
   Setti, "Controllability of periodic linear systems, the Poincare sphere, and quasi-affine
   systems", arXiv:2212.05308, https://arxiv.org/abs/2212.05308, DOI:
   https://doi.org/10.1007/s00498-023-00369-y. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Papers.arxiv_2212_05308.ModulusPolynomial

import PaperLib.LinearAlgebra.Eigenspace.BaseChange
import PaperLib.LinearAlgebra.Eigenspace.Transport
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import TauCeti.LinearAlgebra.TensorProduct.Kernel

/-!
# Real Modulus Subspaces and Internal Direct-Sum Splittings

Building on `Papers.arxiv_2212_05308.ModulusPolynomial`, this module defines the modulus
subspaces `modulusSubspace f P` (`stableSubspace`, `centerSubspace`, `unstableSubspace`,
`centerStableSubspace`, `centerUnstableSubspace`), establishes the primary kernel characterization
`modulusSubspace_eq_ker_aeval`, ternary and finite modulus internal direct-sum decompositions,
conjugation covariance, and inversion symmetry `modulusSubspace_symm`.

## Main declarations

- `Papers.arxiv_2212_05308.modulusSubspace`,
  `Papers.arxiv_2212_05308.modulusSubspace_def`,
  `Papers.arxiv_2212_05308.stableSubspace`, `Papers.arxiv_2212_05308.centerSubspace`,
  `Papers.arxiv_2212_05308.unstableSubspace`,
  `Papers.arxiv_2212_05308.centerStableSubspace`,
  `Papers.arxiv_2212_05308.centerUnstableSubspace`
- `Papers.arxiv_2212_05308.baseChange_modulusSubspace`,
  `Papers.arxiv_2212_05308.modulusSubspace_mono`,
  `Papers.arxiv_2212_05308.realGenEigenspace_le_modulusSubspace`,
  `Papers.arxiv_2212_05308.mapsTo_modulusSubspace`,
  `Papers.arxiv_2212_05308.modulusSubspace_sup`,
  `Papers.arxiv_2212_05308.modulusSubspace_conj`,
  `Papers.arxiv_2212_05308.finrank_modulusSubspace_conj`,
  `Papers.arxiv_2212_05308.stableSubspace_sup_centerSubspace`,
  `Papers.arxiv_2212_05308.centerSubspace_sup_unstableSubspace`
- `Papers.arxiv_2212_05308.modulusSubspace_eq_ker_aeval`,
  `Papers.arxiv_2212_05308.modulusSubspace_isCompl_not`,
  `Papers.arxiv_2212_05308.disjoint_modulusSubspace`,
  `Papers.arxiv_2212_05308.isInternal_stable_center_unstable`,
  `Papers.arxiv_2212_05308.isInternal_modulusSubspace_moduliSet`,
  `Papers.arxiv_2212_05308.modulusSubspace_eq_ne_bot_iff`,
  `Papers.arxiv_2212_05308.pos_of_mem_charpoly_moduliSet`,
  `Papers.arxiv_2212_05308.modulusSubspace_symm`

## Source correspondence

- `main.tex` (`arXiv:2212.05308v1`):
  - Section 3 (`lines 548–596`, , `\eqref{bundle1}`):
    `modulusSubspace`, `modulusSubspace_conj`, `isInternal_modulusSubspace_moduliSet`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_05308

open Module Polynomial Module.End
open scoped TensorProduct

/-! ### Modulus subspaces and basic functoriality -/

section ModulusSubspace

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The real modulus subspace of `f : End ℝ E` associated to a predicate `P : ℝ → Prop`,
defined as the supremum of `realGenEigenspace f μ ⊤` over all `μ : ℂ` with `P ‖μ‖`. -/
noncomputable def modulusSubspace (f : End ℝ E) (P : ℝ → Prop) : Submodule ℝ E :=
  ⨆ (μ : ℂ) (_ : P ‖μ‖), realGenEigenspace f μ ⊤

/-- Definitional unfolding of `modulusSubspace`. -/
theorem modulusSubspace_def (f : End ℝ E) (P : ℝ → Prop) :
    modulusSubspace f P = ⨆ (μ : ℂ) (_ : P ‖μ‖), realGenEigenspace f μ ⊤ := by rfl

/-- The stable subspace `E⁻(f)` corresponding to eigenvalues of modulus `< 1`. -/
noncomputable def stableSubspace (f : End ℝ E) : Submodule ℝ E :=
  modulusSubspace f (· < 1)

/-- The center subspace `E⁰(f)` corresponding to eigenvalues of modulus `= 1`. -/
noncomputable def centerSubspace (f : End ℝ E) : Submodule ℝ E :=
  modulusSubspace f (· = 1)

/-- The unstable subspace `E⁺(f)` corresponding to eigenvalues of modulus `> 1`. -/
noncomputable def unstableSubspace (f : End ℝ E) : Submodule ℝ E :=
  modulusSubspace f (1 < ·)

/-- The center-stable subspace `E⁻,⁰(f)` corresponding to eigenvalues of modulus `≤ 1`. -/
noncomputable def centerStableSubspace (f : End ℝ E) : Submodule ℝ E :=
  modulusSubspace f (· ≤ 1)

/-- The center-unstable subspace `E⁺,⁰(f)` corresponding to eigenvalues of modulus `≥ 1`. -/
noncomputable def centerUnstableSubspace (f : End ℝ E) : Submodule ℝ E :=
  modulusSubspace f (1 ≤ ·)

theorem stableSubspace_def (f : End ℝ E) : stableSubspace f = modulusSubspace f (· < 1) := by rfl
theorem centerSubspace_def (f : End ℝ E) : centerSubspace f = modulusSubspace f (· = 1) := by rfl
theorem unstableSubspace_def (f : End ℝ E) :
    unstableSubspace f = modulusSubspace f (1 < ·) := by rfl
theorem centerStableSubspace_def (f : End ℝ E) :
    centerStableSubspace f = modulusSubspace f (· ≤ 1) := by rfl
theorem centerUnstableSubspace_def (f : End ℝ E) :
    centerUnstableSubspace f = modulusSubspace f (1 ≤ ·) := by rfl

/-- Scalar extension of `modulusSubspace f P` to `ℂ` equals the supremum of complex maximal
generalized eigenspaces at eigenvalues with modulus satisfying `P`. -/
theorem baseChange_modulusSubspace (f : End ℝ E) (P : ℝ → Prop) :
    (modulusSubspace f P).baseChange ℂ =
      ⨆ (μ : ℂ) (_ : P ‖μ‖), maxGenEigenspace (f.baseChange ℂ) μ := by
  rw [modulusSubspace_def, Submodule.baseChange_iSup]
  refine le_antisymm ?_ (iSup₂_le fun μ hμ ↦ ?_)
  · refine iSup_le fun μ ↦ ?_
    rw [Submodule.baseChange_iSup]
    refine iSup_le fun hμ ↦ ?_
    rw [baseChange_realGenEigenspace]
    exact sup_le (le_iSup_of_le μ (le_iSup_of_le hμ le_rfl))
      (le_iSup_of_le (star μ) (le_iSup_of_le (by simpa using hμ) le_rfl))
  · refine le_iSup_of_le μ ?_
    rw [Submodule.baseChange_iSup]
    refine le_iSup_of_le hμ ?_
    rw [baseChange_realGenEigenspace]
    exact le_sup_left

/-- Monotonicity of `modulusSubspace f` in the modulus predicate `P`. -/
theorem modulusSubspace_mono (f : End ℝ E) {P Q : ℝ → Prop} (hPQ : ∀ r, P r → Q r) :
    modulusSubspace f P ≤ modulusSubspace f Q := by
  rw [modulusSubspace_def, modulusSubspace_def]
  exact iSup₂_le fun μ hμ ↦ le_iSup₂_of_le μ (hPQ ‖μ‖ hμ) le_rfl

/-- Every `realGenEigenspace f μ k` with `P ‖μ‖` lies in `modulusSubspace f P`. -/
theorem realGenEigenspace_le_modulusSubspace (f : End ℝ E) {P : ℝ → Prop} {μ : ℂ}
    (hμ : P ‖μ‖) (k : ℕ∞) :
    realGenEigenspace f μ k ≤ modulusSubspace f P := by
  rw [modulusSubspace_def]
  exact (realGenEigenspace_monotone f μ le_top).trans (le_iSup₂_of_le μ hμ le_rfl)

/-- Every `modulusSubspace f P` is `f`-invariant. -/
theorem mapsTo_modulusSubspace (f : End ℝ E) (P : ℝ → Prop) :
    Set.MapsTo f (modulusSubspace f P) (modulusSubspace f P) := by
  intro x hx
  rw [modulusSubspace_def] at hx ⊢
  induction hx using Submodule.iSup_induction' with
  | mem μ y hy =>
    by_cases hμ : P ‖μ‖
    · have hy' : y ∈ realGenEigenspace f μ ⊤ := by simpa [hμ] using hy
      exact Submodule.mem_iSup_of_mem μ
        (Submodule.mem_iSup_of_mem hμ (mapsTo_realGenEigenspace f μ ⊤ hy'))
    · simp only [hμ, iSup_false, Submodule.mem_bot] at hy
      simp [hy]
  | zero => simp
  | add _ _ _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy

/-- The supremum of two modulus subspaces corresponds to the disjunction of the predicates. -/
theorem modulusSubspace_sup (f : End ℝ E) (P Q : ℝ → Prop) :
    modulusSubspace f (fun r ↦ P r ∨ Q r) = modulusSubspace f P ⊔ modulusSubspace f Q := by
  refine le_antisymm ?_
    (sup_le (modulusSubspace_mono f fun _ h ↦ .inl h) (modulusSubspace_mono f fun _ h ↦ .inr h))
  rw [modulusSubspace_def]
  refine iSup₂_le fun μ hμ ↦ ?_
  rcases hμ with hP | hQ
  · exact le_sup_of_le_left (realGenEigenspace_le_modulusSubspace f hP ⊤)
  · exact le_sup_of_le_right (realGenEigenspace_le_modulusSubspace f hQ ⊤)

/-- Conjugating `f` by an isomorphism `e : E ≃ₗ[ℝ] E'` maps `modulusSubspace f P` onto
`modulusSubspace (e.conj f) P`. -/
theorem modulusSubspace_conj {E' : Type*} [AddCommGroup E'] [Module ℝ E']
    (e : E ≃ₗ[ℝ] E') (f : End ℝ E) (P : ℝ → Prop) :
    modulusSubspace (e.conj f) P = (modulusSubspace f P).map (e : E →ₗ[ℝ] E') := by
  simp only [modulusSubspace_def, Submodule.map_iSup, realGenEigenspace_conj]

/-- Conjugating `f` by an isomorphism `e : E ≃ₗ[ℝ] E'` preserves the dimension of
`modulusSubspace f P`. -/
theorem finrank_modulusSubspace_conj {E' : Type*} [AddCommGroup E'] [Module ℝ E']
    (e : E ≃ₗ[ℝ] E') (f : End ℝ E) (P : ℝ → Prop) :
    Module.finrank ℝ (modulusSubspace (e.conj f) P) =
      Module.finrank ℝ (modulusSubspace f P) := by
  rw [modulusSubspace_conj]
  exact ((modulusSubspace f P).equivMapOfInjective (e : E →ₗ[ℝ] E') e.injective).symm.finrank_eq

/-- `E⁻(f) ⊔ E⁰(f) = E⁻,⁰(f)`. -/
theorem stableSubspace_sup_centerSubspace (f : End ℝ E) :
    stableSubspace f ⊔ centerSubspace f = centerStableSubspace f := by
  rw [stableSubspace_def, centerSubspace_def, centerStableSubspace_def, ← modulusSubspace_sup]
  congr 1; ext r; exact le_iff_lt_or_eq.symm

/-- `E⁰(f) ⊔ E⁺(f) = E⁺,⁰(f)`. -/
theorem centerSubspace_sup_unstableSubspace (f : End ℝ E) :
    centerSubspace f ⊔ unstableSubspace f = centerUnstableSubspace f := by
  rw [centerSubspace_def, unstableSubspace_def, centerUnstableSubspace_def, ← modulusSubspace_sup]
  congr 1; ext r
  rw [le_iff_eq_or_lt (a := (1 : ℝ)) (b := r), eq_comm]

end ModulusSubspace

/-! ### Finite-dimensional primary kernel and direct-sum decompositions -/

section FiniteDimensionalModulus

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

private lemma isCoprime_X_sub_C_pow_of_eval_ne_zero {K : Type*} [Field K] {r : K[X]} {μ : K}
    (hμ : r.eval μ ≠ 0) (m : ℕ) : IsCoprime ((X - C μ) ^ m) r := by
  have h1 : IsCoprime (X - C μ) r := by
    obtain ⟨q, hq⟩ := X_sub_C_dvd_sub_C_eval (p := r) (a := μ)
    refine ⟨-C (r.eval μ)⁻¹ * q, C (r.eval μ)⁻¹, ?_⟩
    have hq' : r = (X - C μ) * q + C (r.eval μ) := eq_add_of_sub_eq hq
    calc (-C (r.eval μ)⁻¹ * q) * (X - C μ) + C (r.eval μ)⁻¹ * r
        = C (r.eval μ)⁻¹ * (r - (X - C μ) * q) := by ring
      _ = C (r.eval μ)⁻¹ * (((X - C μ) * q + C (r.eval μ)) - (X - C μ) * q) := by
          conv_lhs => rhs; lhs; rw [hq']
      _ = C (r.eval μ)⁻¹ * C (r.eval μ) := by ring_nf
      _ = 1 := by rw [← C_mul, inv_mul_cancel₀ hμ, C_1]
  exact h1.pow_left

private lemma isCompl_ker_aeval_of_isCoprime {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (f : End R M) {p₁ p₂ : R[X]} (hcop : IsCoprime p₁ p₂)
    (hp : aeval f (p₁ * p₂) = 0) :
    IsCompl (LinearMap.ker (aeval f p₁)) (LinearMap.ker (aeval f p₂)) := by
  obtain ⟨a, b, hab⟩ := hcop
  have hba : aeval f a * aeval f p₁ + aeval f b * aeval f p₂ = 1 := by
    rw [← map_mul, ← map_mul, ← map_add, hab, map_one]
  refine ⟨Submodule.disjoint_def.mpr fun x hx1 hx2 ↦ ?_,
    codisjoint_iff.mpr (eq_top_iff.mpr fun x _ ↦
      Submodule.mem_sup.mpr
        ⟨aeval f (b * p₂) x, ?_, aeval f (a * p₁) x, ?_, ?_⟩)⟩
  · have h1 := congrArg (fun g : End R M ↦ g x) hba
    simp only [LinearMap.add_apply, mul_apply_eq_comp, LinearMap.mem_ker.mp hx1,
      LinearMap.mem_ker.mp hx2, map_zero, add_zero, one_apply_eq_self] at h1
    exact h1.symm
  · rw [LinearMap.mem_ker, ← mul_apply_eq_comp, ← map_mul,
      show p₁ * (b * p₂) = b * (p₁ * p₂) by ring, map_mul, hp, mul_zero, LinearMap.zero_apply]
  · rw [LinearMap.mem_ker, ← mul_apply_eq_comp, ← map_mul,
      show p₂ * (a * p₁) = a * (p₁ * p₂) by ring, map_mul, hp, mul_zero, LinearMap.zero_apply]
  · have h1 := congrArg (fun g : End R M ↦ g x) hba
    simp only [LinearMap.add_apply, one_apply_eq_self] at h1
    rw [map_mul, map_mul]
    calc (aeval f b * aeval f p₂) x + (aeval f a * aeval f p₁) x
        = (aeval f a * aeval f p₁) x + (aeval f b * aeval f p₂) x := add_comm _ _
      _ = x := h1

private lemma sup_eq_of_le_of_isCompl {L : Type*} [CompleteLattice L] [IsModularLattice L]
    {a b c d : L} (hac : a ≤ c) (hbd : b ≤ d) (hab : a ⊔ b = ⊤) (hcd : Disjoint c d) :
    a = c := by
  refine le_antisymm hac ?_
  have h1 : c = (a ⊔ b) ⊓ c := by rw [hab, top_inf_eq]
  rw [h1, sup_inf_assoc_of_le b hac]
  have hbd' : c ⊓ b ≤ c ⊓ d := inf_le_inf_left c hbd
  rw [hcd.eq_bot, le_bot_iff] at hbd'
  rw [inf_comm, hbd', sup_bot_eq]

omit [FiniteDimensional ℝ E] in
private lemma maxGenEigenspace_le_ker_of_coprime {g : End ℂ (ℂ ⊗[ℝ] E)} {q₁ q₂ : ℂ[X]}
    (hq : aeval g (q₁ * q₂) = 0) {μ : ℂ} (hne : q₂.eval μ ≠ 0) :
    g.maxGenEigenspace μ ≤ LinearMap.ker (aeval g q₁) := by
  intro v hv
  obtain ⟨m, hm⟩ := (mem_maxGenEigenspace g μ v).mp hv
  obtain ⟨a, b, hab⟩ := isCoprime_X_sub_C_pow_of_eval_ne_zero hne m
  have hvan : aeval g (a * (X - C μ) ^ m + b * q₂) = 1 := by rw [hab, map_one]
  have h1 := congrArg (fun T : End ℂ (ℂ ⊗[ℝ] E) ↦ T (aeval g q₁ v)) hvan
  simp only [map_add, map_mul, map_pow, map_sub, aeval_X, aeval_C, LinearMap.add_apply,
    mul_apply_eq_comp, one_apply_eq_self] at h1
  have ht1 : ((g - algebraMap ℂ (End ℂ (ℂ ⊗[ℝ] E)) μ) ^ m) (aeval g q₁ v) = 0 := by
    have hcomm : Commute (aeval g q₁) ((g - algebraMap ℂ (End ℂ (ℂ ⊗[ℝ] E)) μ) ^ m) := by
      have hsub : g - algebraMap ℂ (End ℂ (ℂ ⊗[ℝ] E)) μ = aeval g (X - C μ) := by simp
      rw [hsub, ← map_pow]
      exact (Commute.all q₁ ((X - C μ) ^ m)).map (aeval g)
    rw [← mul_apply_eq_comp, ← hcomm.eq, mul_apply_eq_comp,
      Algebra.algebraMap_eq_smul_one, hm, map_zero]
  have ht2 : aeval g q₂ (aeval g q₁ v) = 0 := by
    rw [← mul_apply_eq_comp, ← map_mul, mul_comm, hq, LinearMap.zero_apply]
  rw [ht1, ht2, map_zero, map_zero, add_zero] at h1
  exact h1.symm

/-- Primary-kernel characterization of `modulusSubspace`: whenever a real polynomial `p`
annihilating `f` factors as `p = p₁ * p₂` with `IsCoprime p₁ p₂`, separating complex roots with
modulus satisfying `P` from those with `¬ P`, `modulusSubspace f P` equals `ker (aeval f p₁)`. -/
theorem modulusSubspace_eq_ker_aeval (f : End ℝ E) {P : ℝ → Prop} {p p₁ p₂ : ℝ[X]}
    (hp : aeval f p = 0) (hcop : IsCoprime p₁ p₂) (hmul : p₁ * p₂ = p)
    (h₁ : ∀ z : ℂ, aeval z p₁ = 0 → P ‖z‖)
    (h₂ : ∀ z : ℂ, aeval z p₂ = 0 → ¬ P ‖z‖) :
    modulusSubspace f P = LinearMap.ker (aeval f p₁) := by
  apply (Submodule.baseChange_inj (R := ℝ) (A := ℂ)).mp
  rw [baseChange_modulusSubspace, ← LinearMap.ker_baseChange_of_flat, baseChange_aeval]
  let g := f.baseChange ℂ
  let q₁ := p₁.map (algebraMap ℝ ℂ)
  let q₂ := p₂.map (algebraMap ℝ ℂ)
  have hq : aeval g (q₁ * q₂) = 0 := by
    rw [← Polynomial.map_mul, hmul, ← baseChange_aeval, hp, LinearMap.baseChange_zero]
  have hcompl := isCompl_ker_aeval_of_isCoprime g
    (hcop.map (Polynomial.mapRingHom (algebraMap ℝ ℂ))) hq
  have hL₁ : (⨆ (μ : ℂ) (_ : P ‖μ‖), maxGenEigenspace g μ) ≤ LinearMap.ker (aeval g q₁) :=
    iSup₂_le fun μ hμ ↦ maxGenEigenspace_le_ker_of_coprime hq fun hev ↦
      h₂ μ (by simpa [q₂] using hev) hμ
  have hL₂ : (⨆ (μ : ℂ) (_ : ¬ P ‖μ‖), maxGenEigenspace g μ) ≤ LinearMap.ker (aeval g q₂) :=
    iSup₂_le fun μ hμ ↦ maxGenEigenspace_le_ker_of_coprime (mul_comm q₁ q₂ ▸ hq) fun hev ↦
      hμ (h₁ μ (by simpa [q₁] using hev))
  have htop : (⨆ (μ : ℂ) (_ : P ‖μ‖), maxGenEigenspace g μ) ⊔
      (⨆ (μ : ℂ) (_ : ¬ P ‖μ‖), maxGenEigenspace g μ) = ⊤ := by
    rw [← iSup_maxGenEigenspace_eq_top g]
    refine le_antisymm (sup_le (iSup₂_le fun μ _ ↦ le_iSup _ μ) (iSup₂_le fun μ _ ↦ le_iSup _ μ))
      (iSup_le fun μ ↦ ?_)
    by_cases hμ : P ‖μ‖
    · exact le_sup_of_le_left (le_iSup₂_of_le μ hμ le_rfl)
    · exact le_sup_of_le_right (le_iSup₂_of_le μ hμ le_rfl)
  exact sup_eq_of_le_of_isCompl hL₁ hL₂ htop hcompl.disjoint

/-- In finite dimension, `modulusSubspace f P` and `modulusSubspace f (fun r ↦ ¬ P r)` are
complementary. -/
theorem modulusSubspace_isCompl_not (f : End ℝ E) (P : ℝ → Prop) :
    IsCompl (modulusSubspace f P) (modulusSubspace f (fun r ↦ ¬ P r)) := by
  obtain ⟨p₁, p₂, hcop, hmul, h₁, h₂⟩ :=
    exists_isCoprime_mul_eq_of_norm f.charpoly_monic.ne_zero P
  rw [modulusSubspace_eq_ker_aeval f f.aeval_self_charpoly hcop hmul h₁ h₂,
    modulusSubspace_eq_ker_aeval f f.aeval_self_charpoly hcop.symm (by rw [mul_comm, hmul]) h₂
      fun z hz ↦ not_not.mpr (h₁ z hz)]
  exact isCompl_ker_aeval_of_isCoprime f hcop (by rw [hmul, f.aeval_self_charpoly])

/-- Disjoint modulus predicates yield disjoint modulus subspaces. -/
theorem disjoint_modulusSubspace (f : End ℝ E) {P Q : ℝ → Prop} (hPQ : ∀ r, ¬ (P r ∧ Q r)) :
    Disjoint (modulusSubspace f P) (modulusSubspace f Q) :=
  (modulusSubspace_isCompl_not f P).disjoint.mono_right
    (modulusSubspace_mono f fun r hr hPr ↦ hPQ r ⟨hPr, hr⟩)

/-- `E⁻(f)` and `E⁺,⁰(f)` are complementary. -/
theorem isCompl_stableSubspace_centerUnstableSubspace (f : End ℝ E) :
    IsCompl (stableSubspace f) (centerUnstableSubspace f) := by
  rw [stableSubspace_def, centerUnstableSubspace_def,
    show (fun r : ℝ ↦ 1 ≤ r) = (fun r : ℝ ↦ ¬ r < 1) by ext r; exact not_lt.symm]
  exact modulusSubspace_isCompl_not f (· < 1)

/-- `E⁻,⁰(f)` and `E⁺(f)` are complementary. -/
theorem isCompl_centerStableSubspace_unstableSubspace (f : End ℝ E) :
    IsCompl (centerStableSubspace f) (unstableSubspace f) := by
  rw [centerStableSubspace_def, unstableSubspace_def,
    show (fun r : ℝ ↦ 1 < r) = (fun r : ℝ ↦ ¬ r ≤ 1) by ext r; exact not_le.symm]
  exact modulusSubspace_isCompl_not f (· ≤ 1)

/-- The stable and center subspaces are disjoint. -/
theorem disjoint_stableSubspace_centerSubspace (f : End ℝ E) :
    Disjoint (stableSubspace f) (centerSubspace f) :=
  disjoint_modulusSubspace f fun _ ⟨h1, h2⟩ ↦ h1.ne h2

/-- The stable and unstable subspaces are disjoint. -/
theorem disjoint_stableSubspace_unstableSubspace (f : End ℝ E) :
    Disjoint (stableSubspace f) (unstableSubspace f) :=
  disjoint_modulusSubspace f fun _ ⟨h1, h2⟩ ↦ h1.not_gt h2

/-- The center and unstable subspaces are disjoint. -/
theorem disjoint_centerSubspace_unstableSubspace (f : End ℝ E) :
    Disjoint (centerSubspace f) (unstableSubspace f) :=
  disjoint_modulusSubspace f fun _ ⟨h1, h2⟩ ↦ h2.ne' h1

/-- Independence of the ternary splitting
`![stableSubspace f, centerSubspace f, unstableSubspace f]`. -/
theorem iSupIndep_stable_center_unstable (f : End ℝ E) :
    iSupIndep ![stableSubspace f, centerSubspace f, unstableSubspace f] := by
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s g hg hsum i hi
  have hsum_all : (∑ k : Fin 3, if k ∈ s then g k else 0) = 0 := by
    simpa [Finset.sum_ite_mem, Finset.univ_inter] using hsum
  set x₀ : E := if (0 : Fin 3) ∈ s then g 0 else 0
  set x₁ : E := if (1 : Fin 3) ∈ s then g 1 else 0
  set x₂ : E := if (2 : Fin 3) ∈ s then g 2 else 0
  have hsum3 : x₀ + x₁ + x₂ = 0 := by
    rw [Fin.sum_univ_three] at hsum_all
    exact hsum_all
  have hx₀ : x₀ ∈ stableSubspace f := by
    by_cases h : (0 : Fin 3) ∈ s
    · dsimp only [x₀]
      rw [ite_eq_left_iff.mpr fun hc ↦ absurd h hc]
      exact hg 0 h
    · dsimp only [x₀]
      rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h]
      exact Submodule.zero_mem _
  have hx₁ : x₁ ∈ centerSubspace f := by
    by_cases h : (1 : Fin 3) ∈ s
    · dsimp only [x₁]
      rw [ite_eq_left_iff.mpr fun hc ↦ absurd h hc]
      exact hg 1 h
    · dsimp only [x₁]
      rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h]
      exact Submodule.zero_mem _
  have hx₂ : x₂ ∈ unstableSubspace f := by
    by_cases h : (2 : Fin 3) ∈ s
    · dsimp only [x₂]
      rw [ite_eq_left_iff.mpr fun hc ↦ absurd h hc]
      exact hg 2 h
    · dsimp only [x₂]
      rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h]
      exact Submodule.zero_mem _
  have hx₀_zero : x₀ = 0 := by
    have hmem : x₀ ∈ stableSubspace f ⊓ centerUnstableSubspace f := by
      refine ⟨hx₀, ?_⟩
      rw [show x₀ = -(x₁ + x₂) by rw [eq_neg_iff_add_eq_zero, ← hsum3]; abel]
      refine Submodule.neg_mem _ ?_
      rw [← centerSubspace_sup_unstableSubspace]
      exact Submodule.add_mem_sup hx₁ hx₂
    rwa [(isCompl_stableSubspace_centerUnstableSubspace f).disjoint.eq_bot,
      Submodule.mem_bot] at hmem
  have hx₂_zero : x₂ = 0 := by
    have hmem : x₂ ∈ centerStableSubspace f ⊓ unstableSubspace f := by
      refine ⟨?_, hx₂⟩
      rw [show x₂ = -(x₀ + x₁) by rw [eq_neg_iff_add_eq_zero, ← hsum3]; abel]
      refine Submodule.neg_mem _ ?_
      rw [← stableSubspace_sup_centerSubspace]
      exact Submodule.add_mem_sup hx₀ hx₁
    rwa [(isCompl_centerStableSubspace_unstableSubspace f).disjoint.eq_bot,
      Submodule.mem_bot] at hmem
  have hx₁_zero : x₁ = 0 := by
    have h012 : x₀ + x₁ + x₂ = 0 := hsum3
    rw [hx₀_zero, hx₂_zero, zero_add, add_zero] at h012
    exact h012
  fin_cases i
  · have hi0 : (0 : Fin 3) ∈ s := hi
    exact (ite_eq_left_iff.mpr fun h ↦ absurd hi0 h).symm.trans hx₀_zero
  · have hi1 : (1 : Fin 3) ∈ s := hi
    exact (ite_eq_left_iff.mpr fun h ↦ absurd hi1 h).symm.trans hx₁_zero
  · have hi2 : (2 : Fin 3) ∈ s := hi
    exact (ite_eq_left_iff.mpr fun h ↦ absurd hi2 h).symm.trans hx₂_zero

/-- Ternary internal direct-sum decomposition `E = E⁻(f) ⊕ E⁰(f) ⊕ E⁺(f)`. -/
theorem isInternal_stable_center_unstable (f : End ℝ E) :
    DirectSum.IsInternal ![stableSubspace f, centerSubspace f, unstableSubspace f] := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (iSupIndep_stable_center_unstable f) ?_
  rw [eq_top_iff]
  intro x _
  have htop : stableSubspace f ⊔ (centerSubspace f ⊔ unstableSubspace f) = ⊤ := by
    rw [centerSubspace_sup_unstableSubspace]
    exact (isCompl_stableSubspace_centerUnstableSubspace f).sup_eq_top
  have hx : x ∈ stableSubspace f ⊔ (centerSubspace f ⊔ unstableSubspace f) := htop ▸ trivial
  obtain ⟨x₀, hx₀, x₁₂, hx₁₂, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.mp hx₁₂
  exact Submodule.add_mem _ (Submodule.mem_iSup_of_mem (0 : Fin 3) hx₀)
    (Submodule.add_mem _ (Submodule.mem_iSup_of_mem (1 : Fin 3) hx₁)
      (Submodule.mem_iSup_of_mem (2 : Fin 3) hx₂))

/-- Independence of the modulus subspaces `modulusSubspace f (· = r)` across all `r : ℝ`. -/
theorem iSupIndep_modulusSubspace_eq (f : End ℝ E) :
    iSupIndep (fun r : ℝ ↦ modulusSubspace f (· = r)) := by
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s g hg hsum r hr
  have hdisj : Disjoint (modulusSubspace f (· = r)) (modulusSubspace f (· ≠ r)) :=
    disjoint_modulusSubspace f fun t ⟨ht1, ht2⟩ ↦ ht2 ht1
  have hother : ∑ t ∈ s.erase r, g t ∈ modulusSubspace f (· ≠ r) := by
    refine Submodule.sum_mem _ fun t ht ↦ ?_
    exact modulusSubspace_mono f (fun _ h ↦ h ▸ (Finset.ne_of_mem_erase ht))
      (hg t (Finset.mem_of_mem_erase ht))
  have hsplit : g r + ∑ t ∈ s.erase r, g t = 0 := by
    rwa [Finset.add_sum_erase s g hr]
  have hmem : g r ∈ modulusSubspace f (· = r) ⊓ modulusSubspace f (· ≠ r) :=
    ⟨hg r hr, by rw [eq_neg_of_add_eq_zero_left hsplit]; exact Submodule.neg_mem _ hother⟩
  rw [hdisj.eq_bot, Submodule.mem_bot] at hmem
  exact hmem

/-- Spanning of `E` by `modulusSubspace f (· = r)` over `r ∈ moduliSet f.charpoly`. -/
theorem iSup_modulusSubspace_eq_top (f : End ℝ E) :
    (⨆ r ∈ moduliSet f.charpoly, modulusSubspace f (· = r)) = ⊤ := by
  apply (Submodule.baseChange_inj (R := ℝ) (A := ℂ)).mp
  rw [Submodule.baseChange_top, Submodule.baseChange_iSup]
  refine le_antisymm le_top ?_
  rw [← iSup_maxGenEigenspace_eq_top (f.baseChange ℂ)]
  refine iSup_le fun μ ↦ ?_
  by_cases hμ : maxGenEigenspace (f.baseChange ℂ) μ = ⊥
  · simp [hμ]
  · have heig : Module.End.HasEigenvalue (f.baseChange ℂ) μ := by
      rw [maxGenEigenspace_eq_genEigenspace_finrank] at hμ
      exact hasEigenvalue_of_hasGenEigenvalue hμ
    have hroot : aeval μ f.charpoly = 0 := by
      have hr : (f.baseChange ℂ).charpoly.IsRoot μ :=
        (hasEigenvalue_iff_isRoot_charpoly (f.baseChange ℂ) μ).mp heig
      rwa [LinearMap.charpoly_baseChange, IsRoot.def, eval_map_algebraMap] at hr
    have hmem : ‖μ‖ ∈ moduliSet f.charpoly :=
      (mem_moduliSet f.charpoly_monic.ne_zero).mpr ⟨μ, hroot, rfl⟩
    have h1 : maxGenEigenspace (f.baseChange ℂ) μ ≤
        (modulusSubspace f (· = ‖μ‖)).baseChange ℂ := by
      rw [baseChange_modulusSubspace]
      exact le_iSup₂_of_le μ rfl le_rfl
    have h2 : (modulusSubspace f (· = ‖μ‖)).baseChange ℂ ≤
        (⨆ (_ : ‖μ‖ ∈ moduliSet f.charpoly), modulusSubspace f (· = ‖μ‖)).baseChange ℂ :=
      Submodule.baseChange_mono ℂ
        (le_iSup (fun _ : ‖μ‖ ∈ moduliSet f.charpoly ↦ modulusSubspace f (· = ‖μ‖)) hmem)
    exact h1.trans (h2.trans
      (le_iSup (fun r : ℝ ↦ (⨆ (_ : r ∈ moduliSet f.charpoly),
        modulusSubspace f (· = r)).baseChange ℂ) ‖μ‖))

/-- Internal direct-sum decomposition of `E` into the modulus eigenspaces indexed by
`moduliSet f.charpoly`. -/
theorem isInternal_modulusSubspace_moduliSet (f : End ℝ E) :
    DirectSum.IsInternal (fun r : moduliSet f.charpoly ↦ modulusSubspace f (· = (r : ℝ))) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    ((iSupIndep_modulusSubspace_eq f).comp Subtype.coe_injective) ?_
  simpa [iSup_subtype] using iSup_modulusSubspace_eq_top f

/-- A modulus subspace `modulusSubspace f (· = r)` is nontrivial if and only if `r` is the modulus
of a complex root of `f.charpoly`. -/
theorem modulusSubspace_eq_ne_bot_iff (f : End ℝ E) (r : ℝ) :
    modulusSubspace f (· = r) ≠ ⊥ ↔ r ∈ moduliSet f.charpoly := by
  classical
  constructor
  · intro hne
    by_contra hr
    have hdisj : Disjoint (modulusSubspace f (· = r))
        (⨆ s ∈ moduliSet f.charpoly, modulusSubspace f (· = s)) :=
      (iSupIndep_modulusSubspace_eq f).disjoint_biSup hr
    rw [iSup_modulusSubspace_eq_top, disjoint_top] at hdisj
    exact hne hdisj
  · intro hr hbot
    obtain ⟨μ, hμ, rfl⟩ := (mem_moduliSet f.charpoly_monic.ne_zero).mp hr
    have hbotC : (modulusSubspace f (· = ‖μ‖)).baseChange ℂ = ⊥ := by
      rw [hbot, Submodule.baseChange_bot]
    have hle : maxGenEigenspace (f.baseChange ℂ) μ ≤
        (modulusSubspace f (· = ‖μ‖)).baseChange ℂ := by
      rw [baseChange_modulusSubspace]
      exact le_iSup_of_le μ (le_iSup_of_le rfl le_rfl)
    rw [hbotC, le_bot_iff] at hle
    have heig : Module.End.HasEigenvalue (f.baseChange ℂ) μ := by
      rw [hasEigenvalue_iff_isRoot_charpoly, LinearMap.charpoly_baseChange, IsRoot.def,
        eval_map_algebraMap]
      exact hμ
    have hbot1 : eigenspace (f.baseChange ℂ) μ = ⊥ :=
      eq_bot_iff.mpr ((genEigenspace (f.baseChange ℂ) μ).monotone le_top |>.trans hle.le)
    exact heig hbot1

/-- For an invertible endomorphism `e : E ≃ₗ[ℝ] E`, every root modulus in `moduliSet e.charpoly`
is strictly positive. -/
theorem pos_of_mem_charpoly_moduliSet (e : E ≃ₗ[ℝ] E) {r : ℝ}
    (hr : r ∈ moduliSet (e : End ℝ E).charpoly) : 0 < r := by
  refine pos_of_mem_moduliSet_of_eval_zero_ne_zero ?_ hr
  have hdet : LinearMap.det (e : End ℝ E) ≠ 0 := by
    intro h0
    have hunit : IsUnit (e : End ℝ E) :=
      (LinearMap.GeneralLinearGroup.generalLinearEquiv ℝ E).symm e |>.isUnit
    exact (hunit.map (LinearMap.det : End ℝ E →* ℝ)).ne_zero h0
  rw [LinearMap.det_eq_sign_charpoly_coeff, coeff_zero_eq_eval_zero] at hdet
  intro hev
  rw [hev, mul_zero] at hdet
  exact hdet rfl

end FiniteDimensionalModulus

/-! ### Inversion symmetry for modulus subspaces -/

section InvertibleModulus

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private lemma maxGenEigenspace_zero_eq_bot_of_equiv (eℂ : (ℂ ⊗[ℝ] E) ≃ₗ[ℂ] (ℂ ⊗[ℝ] E)) :
    maxGenEigenspace (eℂ : End ℂ (ℂ ⊗[ℝ] E)) 0 = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  obtain ⟨m, hm⟩ := (mem_maxGenEigenspace (eℂ : End ℂ (ℂ ⊗[ℝ] E)) 0 v).mp hv
  simp only [zero_smul, sub_zero] at hm
  have hpow : ∀ (n : ℕ) (w : ℂ ⊗[ℝ] E),
      ((eℂ : End ℂ (ℂ ⊗[ℝ] E)) ^ n) w = 0 → w = 0 := by
    intro n
    induction n with
    | zero => intro w hw; simpa using hw
    | succ n ih =>
      intro w hw
      rw [pow_succ, mul_apply_eq_comp] at hw
      exact eℂ.injective ((ih (eℂ w) hw).trans (map_zero _).symm)
  exact hpow m v hm

private lemma maxGenEigenspace_symm_eq (eℂ : (ℂ ⊗[ℝ] E) ≃ₗ[ℂ] (ℂ ⊗[ℝ] E)) (u : ℂˣ) :
    maxGenEigenspace (eℂ.symm : End ℂ (ℂ ⊗[ℝ] E)) (↑u⁻¹ : ℂ) =
      maxGenEigenspace (eℂ : End ℂ (ℂ ⊗[ℝ] E)) (u : ℂ) := by
  let f : End ℂ (ℂ ⊗[ℝ] E) := eℂ
  let g : End ℂ (ℂ ⊗[ℝ] E) := eℂ.symm
  have hfac : g - (↑u⁻¹ : ℂ) • (1 : End ℂ (ℂ ⊗[ℝ] E)) =
      (-(↑u⁻¹ : ℂ) • g) * (f - (u : ℂ) • (1 : End ℂ (ℂ ⊗[ℝ] E))) := by
    apply LinearMap.ext; intro x
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
      mul_apply_eq_comp, map_sub, map_smul, f, g, LinearEquiv.coe_coe,
      eℂ.symm_apply_apply]
    rw [smul_smul, show (u : ℂ) * -(↑u⁻¹ : ℂ) = -1 by rw [mul_neg, Units.mul_inv],
      neg_one_smul, sub_neg_eq_add, add_comm, sub_eq_add_neg, neg_smul]
  have hcomm : Commute (-(↑u⁻¹ : ℂ) • g) (f - (u : ℂ) • (1 : End ℂ (ℂ ⊗[ℝ] E))) := by
    rw [Commute, SemiconjBy]
    apply LinearMap.ext; intro x
    simp only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply,
      one_apply_eq_self, map_sub, map_smul, f, g, LinearEquiv.coe_coe,
      eℂ.symm_apply_apply, eℂ.apply_symm_apply]
    rw [smul_sub, smul_smul, smul_smul, neg_mul, mul_neg, Units.inv_mul, Units.mul_inv]
  have hinj : Function.Injective (-(↑u⁻¹ : ℂ) • g) := by
    intro x y hxy
    have h1 := congrArg (fun z ↦ (-(u : ℂ)) • eℂ z) hxy
    simpa [g, smul_smul] using h1
  ext v
  simp only [mem_maxGenEigenspace]
  refine exists_congr fun m ↦ ?_
  rw [hfac, hcomm.mul_pow, mul_apply_eq_comp]
  constructor
  · intro hv
    have hinj_m : Function.Injective ((-(↑u⁻¹ : ℂ) • g) ^ m) := by
      clear hv
      induction m with
      | zero => simp [Function.injective_id]
      | succ k ih =>
        intro x y hxy
        rw [pow_succ, mul_apply_eq_comp, mul_apply_eq_comp] at hxy
        exact hinj (ih hxy)
    exact hinj_m (hv.trans (map_zero _).symm)
  · intro hv
    rw [hv, map_zero]

/-- For an invertible endomorphism `e : E ≃ₗ[ℝ] E`, `modulusSubspace e.symm P` equals
`modulusSubspace e (fun r ↦ 0 < r ∧ P r⁻¹)`. -/
theorem modulusSubspace_symm (e : E ≃ₗ[ℝ] E) (P : ℝ → Prop) :
    modulusSubspace (e.symm : End ℝ E) P =
      modulusSubspace (e : End ℝ E) (fun r ↦ 0 < r ∧ P r⁻¹) := by
  apply (Submodule.baseChange_inj (R := ℝ) (A := ℂ)).mp
  rw [baseChange_modulusSubspace, baseChange_modulusSubspace]
  let eℂ : (ℂ ⊗[ℝ] E) ≃ₗ[ℂ] (ℂ ⊗[ℝ] E) :=
    TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl ℂ ℂ) e
  have he_coe : (eℂ : End ℂ (ℂ ⊗[ℝ] E)) = (e : End ℝ E).baseChange ℂ := by
    apply LinearMap.ext
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul c v => simp [eℂ]
    | add x y hx hy => simp [map_add, hx, hy]
  have he_symm_coe : (eℂ.symm : End ℂ (ℂ ⊗[ℝ] E)) = (e.symm : End ℝ E).baseChange ℂ := by
    apply LinearMap.ext
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul c v => simp [eℂ]
    | add x y hx hy => simp [map_add, hx, hy]
  have hzero' : maxGenEigenspace ((e.symm : End ℝ E).baseChange ℂ) 0 = ⊥ := by
    rw [← he_symm_coe]
    exact maxGenEigenspace_zero_eq_bot_of_equiv eℂ.symm
  refine le_antisymm (iSup₂_le fun μ hμ ↦ ?_) (iSup₂_le fun μ ⟨hμpos, hμP⟩ ↦ ?_)
  · by_cases hμ0 : μ = 0
    · simp [hμ0, hzero']
    · let u : ℂˣ := Units.mk0 μ hμ0
      rw [show μ = (u : ℂ) from rfl, ← he_symm_coe,
        ← maxGenEigenspace_symm_eq eℂ.symm u]
      change maxGenEigenspace (eℂ : End ℂ (ℂ ⊗[ℝ] E)) (↑u⁻¹ : ℂ) ≤ _
      rw [he_coe]
      refine le_iSup_of_le (↑u⁻¹ : ℂ) (le_iSup_of_le ⟨norm_pos_iff.mpr (Units.ne_zero _), ?_⟩
        le_rfl)
      simpa [u, norm_inv] using hμ
  · have hμ0 : μ ≠ 0 := norm_pos_iff.mp hμpos
    let u : ℂˣ := Units.mk0 μ hμ0
    refine le_iSup_of_le (↑u⁻¹ : ℂ) (le_iSup_of_le (by simpa [u, norm_inv] using hμP) ?_)
    rw [← he_symm_coe, maxGenEigenspace_symm_eq eℂ u, he_coe]
    rfl

/-- The stable subspace of `e.symm` equals the unstable subspace of `e`. -/
@[simp]
theorem stableSubspace_symm (e : E ≃ₗ[ℝ] E) :
    stableSubspace (e.symm : End ℝ E) = unstableSubspace (e : End ℝ E) := by
  rw [stableSubspace_def, unstableSubspace_def, modulusSubspace_symm]
  congr 1; ext r
  constructor
  · rintro ⟨hr0, hr⟩; exact (inv_lt_one_iff₀.mp hr).resolve_left (not_le_of_gt hr0)
  · intro hr; exact ⟨zero_lt_one.trans hr, inv_lt_one_of_one_lt₀ hr⟩

/-- The unstable subspace of `e.symm` equals the stable subspace of `e`. -/
@[simp]
theorem unstableSubspace_symm (e : E ≃ₗ[ℝ] E) :
    unstableSubspace (e.symm : End ℝ E) = stableSubspace (e : End ℝ E) := by
  simpa using (stableSubspace_symm e.symm).symm

/-- The center subspace of `e.symm` equals the center subspace of `e`. -/
@[simp]
theorem centerSubspace_symm (e : E ≃ₗ[ℝ] E) :
    centerSubspace (e.symm : End ℝ E) = centerSubspace (e : End ℝ E) := by
  rw [centerSubspace_def, centerSubspace_def, modulusSubspace_symm]
  congr 1; ext r
  constructor
  · rintro ⟨_, hr⟩; exact inv_eq_one.mp hr
  · intro hr; subst hr; norm_num

/-- The center-stable subspace of `e.symm` equals the center-unstable subspace of `e`. -/
@[simp]
theorem centerStableSubspace_symm (e : E ≃ₗ[ℝ] E) :
    centerStableSubspace (e.symm : End ℝ E) = centerUnstableSubspace (e : End ℝ E) := by
  rw [← stableSubspace_sup_centerSubspace, ← centerSubspace_sup_unstableSubspace,
    stableSubspace_symm, centerSubspace_symm, sup_comm]

/-- The center-unstable subspace of `e.symm` equals the center-stable subspace of `e`. -/
@[simp]
theorem centerUnstableSubspace_symm (e : E ≃ₗ[ℝ] E) :
    centerUnstableSubspace (e.symm : End ℝ E) = centerStableSubspace (e : End ℝ E) := by
  simpa using (centerStableSubspace_symm e.symm).symm

end InvertibleModulus

end Papers.arxiv_2212_05308
