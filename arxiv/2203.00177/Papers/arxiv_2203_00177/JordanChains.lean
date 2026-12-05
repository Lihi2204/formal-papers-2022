module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lloyd Nesbitt, "Leveraging the Cayley
   Hamilton Theorem for Efficiently Solving the Jordan Canonical Form Problem",
   arXiv:2203.00177, https://arxiv.org/abs/2203.00177. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.JordanNormalForm.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic

import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Jordan Chains, Reversed Transition Columns, and Maximal Chains

This module formalizes the Jordan-chain definitions and structural results of Lloyd Nesbitt,
*Leveraging the Cayley Hamilton Theorem for Efficiently Solving the Jordan Canonical Form
Problem* (`arXiv:2203.00177`, Sections 2, 3, 4, and 7), under standard Lean axioms:

1. **Jordan chains and reversed transition columns**: `IsJordanChain A lam v₀ r` (`r + 1` non-zero
   iterates `v₀, (A - lam I) v₀, ..., (A - lam I)^r v₀` annihilated at step `r + 1`), its
   generalized-eigenspace characterization `isJordanChain_iff`, reversed column packing
   `jordanChainReversedCols` placing the eigenvector in column `0`, the intertwining relation
   `mul_jordanChainReversedCols`, and linear independence of chain vectors
   (`IsJordanChain.linearIndependent`, `IsJordanChain.linearIndependent_reversedCols`).
2. **Maximal Jordan chains and multiplicity bounds**: `IsMaximalJordanChain A lam v₀ r`,
   filtration stabilization equivalence `isMaximalJordanChain_iff`, existence for every eigenvalue
   over a field (`exists_isMaximalJordanChain_of_hasEigenvalue`), strict monotonicity of
   `genEigenspace` below stabilization (`genEigenspace_strictMono_below_stabilization`), and the
   multiplicity bound `two_mul_len_le_finrank_of_two_maximalChains` justifying Step A.5(ii) / C.1.

## Main declarations

* `IsJordanChain`, `isJordanChain_def`, `mem_genEigenspace_mulVecLin_iff`, `isJordanChain_iff`.
* `jordanChainReversedCols`, `jordanChainReversedCols_def`, `jordanChainReversedCols_apply`,
  `mul_jordanChainReversedCols`, `IsJordanChain.linearIndependent`,
  `IsJordanChain.linearIndependent_reversedCols`.
* `IsMaximalJordanChain`, `isMaximalJordanChain_def`, `isMaximalJordanChain_iff`,
  `exists_isMaximalJordanChain_of_hasEigenvalue`, `genEigenspace_strictMono_below_stabilization`.
* `linearIndependent_two_jordanChains_of_eigenvectors`,
  `two_mul_len_le_finrank_of_two_maximalChains`, `len_le_half_finrank_of_two_maximalChains`.

## Source correspondence

Corresponds to `jordPap.tex`:
* Sections 2–3 (lines 48–69): Jordan chains, generalized eigenspaces `G_A(λ_k, i)`, reversed
  column ordering in `P`, and maximal Jordan chains.
* Section 4, Steps A.3–A.5 & Step C.1 (lines 81–90, 174–176): chain generation, linear
  independence of multiple maximal chains, and the `m + 1 ≤ j_i / 2` bound.
* Section 7 Comments (line 250): strict filtration chain `G_A(λ_i, 1) ⊊ ... ⊊ G_A(λ_i, j_i)`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2203_00177

private theorem sub_algebraMap_pow_mulVec_eq_pow_apply {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (lam : R) (k : ℕ) (v : Fin n → R) :
    ((A - algebraMap R (Matrix (Fin n) (Fin n) R) lam) ^ k) *ᵥ v =
      (((A.mulVecLin : Module.End R (Fin n → R)) -
        lam • (1 : Module.End R (Fin n → R))) ^ k) v := by
  have hlin :
      Matrix.toLinAlgEquiv' ((A - algebraMap R (Matrix (Fin n) (Fin n) R) lam) ^ k) =
        ((A.mulVecLin : Module.End R (Fin n → R)) - lam • (1 : Module.End R (Fin n → R))) ^ k := by
    rw [map_pow, map_sub, AlgEquiv.commutes]; rfl
  exact DFunLike.congr_fun hlin v

/-- Membership of `v : Fin n → R` in `Module.End.genEigenspace A.mulVecLin lam k` is equivalent to
`((A - algebraMap R _ lam) ^ k) *ᵥ v = 0`. -/
theorem mem_genEigenspace_mulVecLin_iff {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (lam : R) (k : ℕ) (v : Fin n → R) :
    v ∈ Module.End.genEigenspace A.mulVecLin lam k ↔
      ((A - algebraMap R (Matrix (Fin n) (Fin n) R) lam) ^ k) *ᵥ v = 0 := by
  rw [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker,
    ← sub_algebraMap_pow_mulVec_eq_pow_apply]

/-- Predicate that a starting vector `v₀ : Fin n → K` generates a Jordan chain of `r + 1`
non-zero vectors `v₀, (A - lam I) v₀, ..., (A - lam I) ^ r v₀` for eigenvalue `lam`, terminated
by `((A - lam I) ^ (r + 1)) *ᵥ v₀ = 0`. -/
def IsJordanChain {n : ℕ} {K : Type*} [CommRing K] (A : Matrix (Fin n) (Fin n) K) (lam : K)
    (v₀ : Fin n → K) (r : ℕ) : Prop :=
  (∀ k ≤ r, ((A - algebraMap K (Matrix (Fin n) (Fin n) K) lam) ^ k) *ᵥ v₀ ≠ 0) ∧
    ((A - algebraMap K (Matrix (Fin n) (Fin n) K) lam) ^ (r + 1)) *ᵥ v₀ = 0

/-- Definitional expansion of `IsJordanChain`. -/
theorem isJordanChain_def {n : ℕ} {K : Type*} [CommRing K] (A : Matrix (Fin n) (Fin n) K)
    (lam : K) (v₀ : Fin n → K) (r : ℕ) :
    IsJordanChain A lam v₀ r ↔
      (∀ k ≤ r, ((A - algebraMap K (Matrix (Fin n) (Fin n) K) lam) ^ k) *ᵥ v₀ ≠ 0) ∧
        ((A - algebraMap K (Matrix (Fin n) (Fin n) K) lam) ^ (r + 1)) *ᵥ v₀ = 0 := by rfl

/-- A vector `v₀` generates a Jordan chain of index `r` (length `r + 1`) for `lam` if and only if
`v₀` lies in `Module.End.genEigenspace A.mulVecLin lam (r + 1)` and not in
`Module.End.genEigenspace A.mulVecLin lam r`. -/
@[simp, grind =]
theorem isJordanChain_iff {n : ℕ} {K : Type*} [CommRing K] (A : Matrix (Fin n) (Fin n) K)
    (lam : K) (v₀ : Fin n → K) (r : ℕ) :
    IsJordanChain A lam v₀ r ↔
      v₀ ∈ Module.End.genEigenspace A.mulVecLin lam (r + 1) ∧
        v₀ ∉ Module.End.genEigenspace A.mulVecLin lam r := by
  rw [← show ((r + 1 : ℕ) : ℕ∞) = (r : ℕ∞) + 1 by simp, isJordanChain_def,
    mem_genEigenspace_mulVecLin_iff, mem_genEigenspace_mulVecLin_iff]
  refine ⟨fun ⟨hne, hzero⟩ ↦ ⟨hzero, hne r le_rfl⟩,
    fun ⟨hzero, hnot⟩ ↦ ⟨fun k hk hk0 ↦ hnot ?_, hzero⟩⟩
  rw [show r = r - k + k from (Nat.sub_add_cancel hk).symm, pow_add, ← Matrix.mulVec_mulVec, hk0,
    Matrix.mulVec_zero]

/-- The `n × (r + 1)` matrix whose columns list the Jordan chain generated by `v₀` in reverse
order `[(A - lam I) ^ r v₀, ..., (A - lam I) v₀, v₀]`, placing the eigenvector in column `0`. -/
def jordanChainReversedCols {n : ℕ} {K : Type*} [CommRing K] (A : Matrix (Fin n) (Fin n) K)
    (lam : K) (v₀ : Fin n → K) (r : ℕ) : Matrix (Fin n) (Fin (r + 1)) K :=
  Matrix.of fun i j ↦
    (((A - algebraMap K (Matrix (Fin n) (Fin n) K) lam) ^ (r - (j : ℕ))) *ᵥ v₀) i

/-- Definitional expansion of `jordanChainReversedCols`. -/
theorem jordanChainReversedCols_def {n : ℕ} {K : Type*} [CommRing K]
    (A : Matrix (Fin n) (Fin n) K) (lam : K) (v₀ : Fin n → K) (r : ℕ) :
    jordanChainReversedCols A lam v₀ r =
      Matrix.of fun i (j : Fin (r + 1)) ↦
        (((A - algebraMap K (Matrix (Fin n) (Fin n) K) lam) ^ (r - (j : ℕ))) *ᵥ v₀) i := by rfl

/-- Entrywise evaluation of `jordanChainReversedCols`. -/
@[simp, grind =]
theorem jordanChainReversedCols_apply {n : ℕ} {K : Type*} [CommRing K]
    (A : Matrix (Fin n) (Fin n) K) (lam : K) (v₀ : Fin n → K) (r : ℕ) (i : Fin n)
    (j : Fin (r + 1)) :
    jordanChainReversedCols A lam v₀ r i j =
      (((A - algebraMap K (Matrix (Fin n) (Fin n) K) lam) ^ (r - (j : ℕ))) *ᵥ v₀) i := by rfl

/-- Whenever `((A - algebraMap K _ lam) ^ (r + 1)) *ᵥ v₀ = 0`, multiplying `A` on the right by
`jordanChainReversedCols A lam v₀ r` intertwines `A` with `Matrix.upperJordanBlock (r + 1) lam`. -/
theorem mul_jordanChainReversedCols {n : ℕ} {K : Type*} [CommRing K]
    (A : Matrix (Fin n) (Fin n) K) (lam : K) (v₀ : Fin n → K) (r : ℕ)
    (hzero : ((A - algebraMap K (Matrix (Fin n) (Fin n) K) lam) ^ (r + 1)) *ᵥ v₀ = 0) :
    A * jordanChainReversedCols A lam v₀ r =
      jordanChainReversedCols A lam v₀ r * Matrix.upperJordanBlock (r + 1) lam := by
  let N : Matrix (Fin n) (Fin n) K := A - algebraMap K (Matrix (Fin n) (Fin n) K) lam
  have hA : A = N + algebraMap K (Matrix (Fin n) (Fin n) K) lam := (sub_add_cancel A _).symm
  ext i j
  have hcol : (A * jordanChainReversedCols A lam v₀ r) i j =
      (A *ᵥ ((N ^ (r - (j : ℕ))) *ᵥ v₀)) i := by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, N]
  rw [hcol, hA, Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_mulVec, ← pow_succ']
  have hlam : ((algebraMap K (Matrix (Fin n) (Fin n) K) lam) *ᵥ ((N ^ (r - (j : ℕ))) *ᵥ v₀)) i =
      lam * (((N ^ (r - (j : ℕ))) *ᵥ v₀) i) := by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply,
      smul_eq_mul]
  rw [hlam]
  rcases Nat.eq_zero_or_pos (j : ℕ) with hj0 | hjpos
  · rw [show r - (j : ℕ) + 1 = r + 1 by omega, hzero, Pi.zero_apply, zero_add, Matrix.mul_apply,
      Finset.sum_eq_single j]
    · simp [jordanChainReversedCols_apply, N, mul_comm]
    · exact fun k _ hkj ↦ by rw [Matrix.upperJordanBlock_apply_of_ne _ _ hkj (by omega), mul_zero]
    · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ j))
  · have hj_lt : (j : ℕ) < r + 1 := j.isLt
    let j' : Fin (r + 1) := ⟨(j : ℕ) - 1, by omega⟩
    have hj_ne : j' ≠ j := Fin.ne_of_val_ne (by dsimp [j']; omega)
    rw [show r - (j : ℕ) + 1 = r - (j' : ℕ) by dsimp [j']; omega, Matrix.mul_apply,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j'), Finset.sum_eq_single j]
    · rw [Matrix.upperJordanBlock_apply_superdiag _ _ (by dsimp [j']; omega),
        Matrix.upperJordanBlock_apply_diag, mul_one]
      simp [jordanChainReversedCols_apply, N, mul_comm]
    · intro k hk hkj
      have hkj' : k ≠ j' := (Finset.mem_erase.mp hk).1
      rw [Matrix.upperJordanBlock_apply_of_ne _ _ hkj
        (fun heq ↦ hkj' (Fin.ext (by dsimp [j']; omega))), mul_zero]
    · exact fun hmem ↦ False.elim (hmem (Finset.mem_erase.mpr ⟨hj_ne.symm, Finset.mem_univ j⟩))

/-- Over a field, the `r + 1` vectors `((A - lam I) ^ j) *ᵥ v₀` (`j : Fin (r + 1)`) of a Jordan
chain are linearly independent. -/
theorem IsJordanChain.linearIndependent {n : ℕ} {K : Type*} [Field K]
    {A : Matrix (Fin n) (Fin n) K} {lam : K} {v₀ : Fin n → K} {r : ℕ}
    (hc : IsJordanChain A lam v₀ r) :
    LinearIndependent K (fun j : Fin (r + 1) ↦
      ((A - algebraMap K (Matrix (Fin n) (Fin n) K) lam) ^ (j : ℕ)) *ᵥ v₀) := by
  let N : Matrix (Fin n) (Fin n) K := A - algebraMap K (Matrix (Fin n) (Fin n) K) lam
  obtain ⟨hne, hzero⟩ := (isJordanChain_def A lam v₀ r).mp hc
  rw [Fintype.linearIndependent_iff]; intro a ha j
  suffices ∀ m : ℕ, ∀ q : Fin (r + 1), (q : ℕ) = m → a q = 0 from this j j rfl
  intro m; induction m using Nat.strong_induction_on with
  | _ m ih =>
    rintro q rfl
    have hq_le : (q : ℕ) ≤ r := Nat.lt_succ_iff.mp q.isLt
    have happ := congrArg (fun u ↦ (N ^ (r - (q : ℕ))) *ᵥ u) ha
    rw [Matrix.mulVec_zero, Matrix.mulVec_sum, Finset.sum_eq_single q] at happ
    · rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← pow_add, Nat.sub_add_cancel hq_le] at happ
      exact (smul_eq_zero.mp happ).resolve_right (hne r le_rfl)
    · intro q' _ hq'
      rcases lt_or_gt_of_ne (Fin.val_injective.ne hq') with hlt | hgt
      · rw [ih q' hlt q' rfl, zero_smul, Matrix.mulVec_zero]
      · rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← pow_add,
          show r - (q : ℕ) + (q' : ℕ) = (r - (q : ℕ) + (q' : ℕ) - (r + 1)) + (r + 1) by omega,
          pow_add, ← Matrix.mulVec_mulVec, hzero, Matrix.mulVec_zero, smul_zero]
    · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ q))

/-- Over a field, the columns of `jordanChainReversedCols A lam v₀ r` are linearly independent
whenever `IsJordanChain A lam v₀ r`. -/
theorem IsJordanChain.linearIndependent_reversedCols {n : ℕ} {K : Type*} [Field K]
    {A : Matrix (Fin n) (Fin n) K} {lam : K} {v₀ : Fin n → K} {r : ℕ}
    (hc : IsJordanChain A lam v₀ r) :
    LinearIndependent K (fun j : Fin (r + 1) ↦ fun i ↦ jordanChainReversedCols A lam v₀ r i j) := by
  rw [show (fun j : Fin (r + 1) ↦ fun i ↦ jordanChainReversedCols A lam v₀ r i j) =
      (fun j : Fin (r + 1) ↦
        ((A - algebraMap K (Matrix (Fin n) (Fin n) K) lam) ^ (j : ℕ)) *ᵥ v₀) ∘ Fin.revPerm by
    ext j i; simp [Fin.val_rev]]
  exact hc.linearIndependent.comp Fin.revPerm Fin.revPerm.injective

/-- Predicate that `v₀` generates a Jordan chain of index `r` (length `r + 1`) for `lam` and every
Jordan chain for `lam` has index at most `r` (length at most `r + 1`). -/
def IsMaximalJordanChain {n : ℕ} {K : Type*} [CommRing K] (A : Matrix (Fin n) (Fin n) K)
    (lam : K) (v₀ : Fin n → K) (r : ℕ) : Prop :=
  IsJordanChain A lam v₀ r ∧ ∀ (w : Fin n → K) (s : ℕ), IsJordanChain A lam w s → s ≤ r

/-- Definitional expansion of `IsMaximalJordanChain`. -/
theorem isMaximalJordanChain_def {n : ℕ} {K : Type*} [CommRing K]
    (A : Matrix (Fin n) (Fin n) K) (lam : K) (v₀ : Fin n → K) (r : ℕ) :
    IsMaximalJordanChain A lam v₀ r ↔
      IsJordanChain A lam v₀ r ∧ ∀ (w : Fin n → K) (s : ℕ), IsJordanChain A lam w s → s ≤ r := by
  rfl

private theorem enat_coe_pred_add_one {t : ℕ} (ht : 0 < t) :
    ((t - 1 : ℕ) : ℕ∞) + 1 = (t : ℕ∞) :=
  (Nat.cast_succ (t - 1)).symm.trans (congrArg Nat.cast (Nat.sub_add_cancel ht))

private theorem exists_isJordanChain_of_mem_maxGenEigenspace_ne_zero {n : ℕ} {K : Type*}
    [CommRing K] {A : Matrix (Fin n) (Fin n) K} {lam : K} {w : Fin n → K}
    (hw : w ∈ Module.End.maxGenEigenspace A.mulVecLin lam) (hne : w ≠ 0) :
    ∃ s : ℕ, IsJordanChain A lam w s := by
  classical
  have hex : ∃ m : ℕ, w ∈ Module.End.genEigenspace A.mulVecLin lam m := by
    obtain ⟨m, hm⟩ := (Module.End.mem_maxGenEigenspace A.mulVecLin lam w).mp hw
    exact ⟨m, Module.End.mem_genEigenspace_nat.mpr hm⟩
  let t : ℕ := Nat.find hex
  have ht_spec : w ∈ Module.End.genEigenspace A.mulVecLin lam t := Nat.find_spec hex
  have ht_pos : 0 < t := by
    rcases Nat.eq_zero_or_pos t with ht0 | hpos
    · rw [ht0, Nat.cast_zero, Module.End.genEigenspace_zero, Submodule.mem_bot] at ht_spec
      exact False.elim (hne ht_spec)
    · exact hpos
  refine ⟨t - 1, ?_⟩
  rw [isJordanChain_iff, enat_coe_pred_add_one ht_pos]
  exact ⟨ht_spec, Nat.find_min hex (by omega)⟩

/-- Characterization of `IsMaximalJordanChain` via stabilization of the generalized eigenspace
filtration at `r + 1`. -/
theorem isMaximalJordanChain_iff {n : ℕ} {K : Type*} [CommRing K]
    (A : Matrix (Fin n) (Fin n) K) (lam : K) (v₀ : Fin n → K) (r : ℕ) :
    IsMaximalJordanChain A lam v₀ r ↔
      v₀ ∈ Module.End.maxGenEigenspace A.mulVecLin lam ∧
        v₀ ∉ Module.End.genEigenspace A.mulVecLin lam r ∧
        Module.End.genEigenspace A.mulVecLin lam (r + 1) =
          Module.End.maxGenEigenspace A.mulVecLin lam := by
  let f : Module.End K (Fin n → K) := A.mulVecLin
  have hcast : ((r + 1 : ℕ) : ℕ∞) = (r : ℕ∞) + 1 := by simp
  rw [isMaximalJordanChain_def, isJordanChain_iff, ← hcast]
  constructor
  · rintro ⟨⟨hv_mem, hv_not⟩, hmax⟩
    refine ⟨f.genEigenspace_le_maximal lam (r + 1) hv_mem, hv_not,
      le_antisymm (f.genEigenspace_le_maximal lam (r + 1)) fun w hw ↦ ?_⟩
    by_cases hw0 : w = 0
    · rw [hw0]; exact Submodule.zero_mem _
    · obtain ⟨s, hs⟩ := exists_isJordanChain_of_mem_maxGenEigenspace_ne_zero hw hw0
      have hsr : s ≤ r := hmax w s hs
      have hs_mem : w ∈ f.genEigenspace lam (s + 1 : ℕ) := by
        have hscast : ((s + 1 : ℕ) : ℕ∞) = (s : ℕ∞) + 1 := by simp
        rw [hscast]; exact ((isJordanChain_iff A lam w s).mp hs).1
      exact (f.genEigenspace lam).monotone (by exact_mod_cast Nat.add_le_add_right hsr 1) hs_mem
  · rintro ⟨hv_max, hv_not, hstab⟩
    change (v₀ ∈ f.genEigenspace lam (r + 1 : ℕ) ∧ v₀ ∉ f.genEigenspace lam r) ∧ _
    rw [hstab]
    refine ⟨⟨hv_max, hv_not⟩, fun w s hs ↦ ?_⟩
    obtain ⟨hw_mem, hw_not⟩ := (isJordanChain_iff A lam w s).mp hs
    have hscast : ((s + 1 : ℕ) : ℕ∞) = (s : ℕ∞) + 1 := by simp
    rw [← hscast] at hw_mem
    have hw_r : w ∈ f.genEigenspace lam (r + 1 : ℕ) :=
      hstab ▸ f.genEigenspace_le_maximal lam (s + 1) hw_mem
    by_contra! hlt
    exact hw_not ((f.genEigenspace lam).monotone (by exact_mod_cast hlt) hw_r)

/-- Over a field, every eigenvalue `lam` of `A.mulVecLin` admits a maximal Jordan chain. -/
theorem exists_isMaximalJordanChain_of_hasEigenvalue {n : ℕ} {K : Type*} [Field K]
    {A : Matrix (Fin n) (Fin n) K} {lam : K} (heig : Module.End.HasEigenvalue A.mulVecLin lam) :
    ∃ (v₀ : Fin n → K) (r : ℕ), IsMaximalJordanChain A lam v₀ r := by
  classical
  let f : Module.End K (Fin n → K) := A.mulVecLin
  have hex : ∃ m : ℕ, f.genEigenspace lam m = f.maxGenEigenspace lam :=
    ⟨Module.finrank K (Fin n → K),
      (Module.End.maxGenEigenspace_eq_genEigenspace_finrank f lam).symm⟩
  let m : ℕ := Nat.find hex
  have hm_spec : f.genEigenspace lam m = f.maxGenEigenspace lam := Nat.find_spec hex
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with hm0 | hpos
    · rw [hm0, Nat.cast_zero, Module.End.genEigenspace_zero] at hm_spec
      have hne_bot : f.eigenspace lam ≠ ⊥ := Module.End.hasEigenvalue_iff.mp heig
      exact False.elim (hne_bot (eq_bot_iff.mpr (hm_spec ▸ f.eigenspace_le_maxGenEigenspace)))
    · exact hpos
  let r : ℕ := m - 1
  have hr_ne : f.genEigenspace lam r ≠ f.maxGenEigenspace lam := Nat.find_min hex (by omega)
  have hnot_le : ¬ f.maxGenEigenspace lam ≤ f.genEigenspace lam r :=
    fun hle ↦ hr_ne (le_antisymm (f.genEigenspace_le_maximal lam r) hle)
  obtain ⟨v₀, hv_max, hv_not⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_le
  refine ⟨v₀, r, (isMaximalJordanChain_iff A lam v₀ r).mpr ⟨hv_max, hv_not, ?_⟩⟩
  change f.genEigenspace lam (((m - 1 : ℕ) : ℕ∞) + 1) = f.maxGenEigenspace lam
  rw [enat_coe_pred_add_one hm_pos, hm_spec]

/-- If `v₀` generates a maximal Jordan chain of index `r` (length `r + 1`) for `lam`, then the
generalized eigenspaces strictly increase at every step up to `r + 1` and stabilize at
`Module.End.maxGenEigenspace A.mulVecLin lam` from `r + 1` onward. -/
theorem genEigenspace_strictMono_below_stabilization {n : ℕ} {K : Type*} [CommRing K]
    {A : Matrix (Fin n) (Fin n) K} {lam : K} {v₀ : Fin n → K} {r : ℕ}
    (hc : IsMaximalJordanChain A lam v₀ r) :
    (∀ k ≤ r,
        Module.End.genEigenspace A.mulVecLin lam k <
          Module.End.genEigenspace A.mulVecLin lam (k + 1)) ∧
      (∀ m ≥ r + 1,
        Module.End.genEigenspace A.mulVecLin lam m =
          Module.End.maxGenEigenspace A.mulVecLin lam) := by
  let f : Module.End K (Fin n → K) := A.mulVecLin
  obtain ⟨_, _, hstab⟩ := (isMaximalJordanChain_iff A lam v₀ r).mp hc
  obtain ⟨hne, hzero⟩ := (isJordanChain_def A lam v₀ r).mp hc.1
  refine ⟨fun k hk ↦ ?_, fun m hm ↦ ?_⟩
  · have hcast : ((k + 1 : ℕ) : ℕ∞) = (k : ℕ∞) + 1 := by simp
    change f.genEigenspace lam k < f.genEigenspace lam ((k : ℕ∞) + 1)
    rw [← hcast]
    refine lt_of_le_of_ne ((f.genEigenspace lam).monotone (by exact_mod_cast Nat.le_succ k))
      fun heq ↦ ?_
    let u : Fin n → K := ((A - algebraMap K (Matrix (Fin n) (Fin n) K) lam) ^ (r - k)) *ᵥ v₀
    have hu_succ : u ∈ f.genEigenspace lam (k + 1 : ℕ) := by
      rw [mem_genEigenspace_mulVecLin_iff, Matrix.mulVec_mulVec, ← pow_add,
        show k + 1 + (r - k) = r + 1 by omega]
      exact hzero
    have hu_k : u ∈ f.genEigenspace lam k := heq ▸ hu_succ
    rw [mem_genEigenspace_mulVecLin_iff, Matrix.mulVec_mulVec, ← pow_add,
      Nat.add_sub_of_le hk] at hu_k
    exact hne r le_rfl hu_k
  · apply le_antisymm (f.genEigenspace_le_maximal lam m)
    have hle : (r : ℕ∞) + 1 ≤ (m : ℕ∞) := by
      rw [← Nat.cast_one, ← Nat.cast_add]; exact_mod_cast hm
    change f.maxGenEigenspace lam ≤ f.genEigenspace lam m
    rw [← hstab]; exact (f.genEigenspace lam).monotone hle

private theorem sum_pow_mulVec_chain_eq {n : ℕ} {K : Type*} [CommRing K]
    (N : Matrix (Fin n) (Fin n) K) {u₀ : Fin n → K} {len d : ℕ}
    (hu0 : (N ^ (len + 1)) *ᵥ u₀ = 0) (coeff : Fin (len + 1) → K)
    (hvanish : ∀ p : Fin (len + 1), d < len - (p : ℕ) → coeff p = 0) :
    ∑ p : Fin (len + 1), (N ^ d) *ᵥ (coeff p • ((N ^ (p : ℕ)) *ᵥ u₀)) =
      (if hd : d ≤ len then coeff ⟨len - d, by omega⟩ else 0) • ((N ^ len) *ᵥ u₀) := by
  split_ifs with hd
  · let p₀ : Fin (len + 1) := ⟨len - d, by omega⟩
    have hp₀_val : (p₀ : ℕ) = len - d := rfl
    rw [Finset.sum_eq_single p₀]
    · rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← pow_add,
        show d + (p₀ : ℕ) = len by omega]
    · intro p _ hp
      have hp_le : (p : ℕ) ≤ len := Nat.lt_succ_iff.mp p.isLt
      rcases lt_or_gt_of_ne (Fin.val_injective.ne hp) with hlt | hgt
      · rw [hvanish p (by omega), zero_smul, Matrix.mulVec_zero]
      · rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← pow_add,
          show d + (p : ℕ) = (d + (p : ℕ) - (len + 1)) + (len + 1) by omega,
          pow_add, ← Matrix.mulVec_mulVec, hu0, Matrix.mulVec_zero, smul_zero]
    · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ p₀))
  · rw [zero_smul]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← pow_add,
      show d + (p : ℕ) = (d + (p : ℕ) - (len + 1)) + (len + 1) by omega,
      pow_add, ← Matrix.mulVec_mulVec, hu0, Matrix.mulVec_zero, smul_zero]

/-- If two Jordan chains for the same eigenvalue `lam` have linearly independent terminal
eigenvectors `((A - lam I) ^ r) *ᵥ v₀` and `((A - lam I) ^ s) *ᵥ w₀`, then the combined
`(r + 1) + (s + 1)` vectors of both chains are linearly independent. -/
theorem linearIndependent_two_jordanChains_of_eigenvectors {n : ℕ} {K : Type*} [Field K]
    {A : Matrix (Fin n) (Fin n) K} {lam : K} {v₀ w₀ : Fin n → K} {r s : ℕ}
    (hv : IsJordanChain A lam v₀ r) (hw : IsJordanChain A lam w₀ s)
    (heig_ind : LinearIndependent K
      ![((A - algebraMap K (Matrix (Fin n) (Fin n) K) lam) ^ r) *ᵥ v₀,
        ((A - algebraMap K (Matrix (Fin n) (Fin n) K) lam) ^ s) *ᵥ w₀]) :
    LinearIndependent K
      (Sum.elim
        (fun p : Fin (r + 1) ↦
          ((A - algebraMap K (Matrix (Fin n) (Fin n) K) lam) ^ (p : ℕ)) *ᵥ v₀)
        (fun q : Fin (s + 1) ↦
          ((A - algebraMap K (Matrix (Fin n) (Fin n) K) lam) ^ (q : ℕ)) *ᵥ w₀)) := by
  let N : Matrix (Fin n) (Fin n) K := A - algebraMap K (Matrix (Fin n) (Fin n) K) lam
  have hv0 : (N ^ (r + 1)) *ᵥ v₀ = 0 := ((isJordanChain_def A lam v₀ r).mp hv).2
  have hw0 : (N ^ (s + 1)) *ᵥ w₀ = 0 := ((isJordanChain_def A lam w₀ s).mp hw).2
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fintype.sum_sum_type] at hc
  let M : ℕ := max r s
  have hstep : ∀ t : ℕ, t ≤ M →
      (∀ p : Fin (r + 1), r - (p : ℕ) = M - t → c (.inl p) = 0) ∧
        (∀ q : Fin (s + 1), s - (q : ℕ) = M - t → c (.inr q) = 0) := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro ht
      let d : ℕ := M - t
      have happ := congrArg (fun u ↦ (N ^ d) *ᵥ u) hc
      rw [Matrix.mulVec_zero, Matrix.mulVec_add, Matrix.mulVec_sum, Matrix.mulVec_sum] at happ
      simp only [Sum.elim_inl, Sum.elim_inr] at happ
      change (∑ p : Fin (r + 1), (N ^ d) *ᵥ (c (.inl p) • ((N ^ (p : ℕ)) *ᵥ v₀))) +
          (∑ q : Fin (s + 1), (N ^ d) *ᵥ (c (.inr q) • ((N ^ (q : ℕ)) *ᵥ w₀))) = 0 at happ
      have hsum_v := sum_pow_mulVec_chain_eq N (d := d) hv0 (fun p ↦ c (.inl p)) fun p hp ↦ by
        have hrm : r - (p : ℕ) ≤ M := (Nat.sub_le r p).trans (le_max_left r s)
        exact (ih (M - (r - (p : ℕ))) (by omega) (Nat.sub_le _ _)).1 p (by omega)
      have hsum_w := sum_pow_mulVec_chain_eq N (d := d) hw0 (fun q ↦ c (.inr q)) fun q hq ↦ by
        have hsm : s - (q : ℕ) ≤ M := (Nat.sub_le s q).trans (le_max_right r s)
        exact (ih (M - (s - (q : ℕ))) (by omega) (Nat.sub_le _ _)).2 q (by omega)
      rw [hsum_v, hsum_w] at happ
      let coeff : Fin 2 → K :=
        ![if hdr : d ≤ r then c (.inl ⟨r - d, by omega⟩) else 0,
          if hds : d ≤ s then c (.inr ⟨s - d, by omega⟩) else 0]
      have hrel : ∑ idx : Fin 2, coeff idx • ![((N ^ r) *ᵥ v₀), ((N ^ s) *ᵥ w₀)] idx = 0 := by
        simpa [Fin.sum_univ_two, coeff] using happ
      have h0 : coeff 0 = 0 := Fintype.linearIndependent_iff.mp heig_ind coeff hrel 0
      have h1 : coeff 1 = 0 := Fintype.linearIndependent_iff.mp heig_ind coeff hrel 1
      refine ⟨fun p hp ↦ ?_, fun q hq ↦ ?_⟩
      · have hp_le : (p : ℕ) ≤ r := Nat.lt_succ_iff.mp p.isLt
        have hdr : d ≤ r := by omega
        dsimp [coeff] at h0; split_ifs at h0
        rwa [show p = ⟨r - d, by omega⟩ from Fin.ext (by dsimp; omega)]
      · have hq_le : (q : ℕ) ≤ s := Nat.lt_succ_iff.mp q.isLt
        have hds : d ≤ s := by omega
        dsimp [coeff] at h1; split_ifs at h1
        rwa [show q = ⟨s - d, by omega⟩ from Fin.ext (by dsimp; omega)]
  rintro (p | q)
  · have hrm : r - (p : ℕ) ≤ M := (Nat.sub_le r p).trans (le_max_left r s)
    exact (hstep (M - (r - (p : ℕ))) (Nat.sub_le _ _)).1 p (by omega)
  · have hsm : s - (q : ℕ) ≤ M := (Nat.sub_le s q).trans (le_max_right r s)
    exact (hstep (M - (s - (q : ℕ))) (Nat.sub_le _ _)).2 q (by omega)

/-- When two maximal Jordan chains of index `m` (length `m + 1`) for eigenvalue `lam` have linearly
independent terminal eigenvectors, `2 * (m + 1)` does not exceed the dimension of
`Module.End.maxGenEigenspace A.mulVecLin lam`. -/
theorem two_mul_len_le_finrank_of_two_maximalChains {n : ℕ} {K : Type*} [Field K]
    {A : Matrix (Fin n) (Fin n) K} {lam : K} {v₀ w₀ : Fin n → K} {m : ℕ}
    (hv : IsMaximalJordanChain A lam v₀ m) (hw : IsMaximalJordanChain A lam w₀ m)
    (heig_ind : LinearIndependent K
      ![((A - algebraMap K (Matrix (Fin n) (Fin n) K) lam) ^ m) *ᵥ v₀,
        ((A - algebraMap K (Matrix (Fin n) (Fin n) K) lam) ^ m) *ᵥ w₀]) :
    2 * (m + 1) ≤ Module.finrank K (Module.End.maxGenEigenspace A.mulVecLin lam) := by
  let N : Matrix (Fin n) (Fin n) K := A - algebraMap K (Matrix (Fin n) (Fin n) K) lam
  let fam : Fin (m + 1) ⊕ Fin (m + 1) → Fin n → K :=
    Sum.elim (fun p ↦ (N ^ (p : ℕ)) *ᵥ v₀) (fun q ↦ (N ^ (q : ℕ)) *ᵥ w₀)
  have hli : LinearIndependent K fam :=
    linearIndependent_two_jordanChains_of_eigenvectors hv.1 hw.1 heig_ind
  have hv0 : (N ^ (m + 1)) *ᵥ v₀ = 0 := ((isJordanChain_def A lam v₀ m).mp hv.1).2
  have hw0 : (N ^ (m + 1)) *ᵥ w₀ = 0 := ((isJordanChain_def A lam w₀ m).mp hw.1).2
  have hmem : ∀ idx, fam idx ∈ Module.End.maxGenEigenspace A.mulVecLin lam := by
    rintro (p | q)
    · refine Module.End.genEigenspace_le_maximal A.mulVecLin lam (m + 1) ?_
      rw [mem_genEigenspace_mulVecLin_iff]
      change (N ^ (m + 1)) *ᵥ ((N ^ (p : ℕ)) *ᵥ v₀) = 0
      rw [Matrix.mulVec_mulVec, ← pow_add, add_comm, pow_add, ← Matrix.mulVec_mulVec, hv0,
        Matrix.mulVec_zero]
    · refine Module.End.genEigenspace_le_maximal A.mulVecLin lam (m + 1) ?_
      rw [mem_genEigenspace_mulVecLin_iff]
      change (N ^ (m + 1)) *ᵥ ((N ^ (q : ℕ)) *ᵥ w₀) = 0
      rw [Matrix.mulVec_mulVec, ← pow_add, add_comm, pow_add, ← Matrix.mulVec_mulVec, hw0,
        Matrix.mulVec_zero]
  have hdim := Submodule.finrank_mono (Submodule.span_le.mpr (Set.range_subset_iff.mpr hmem))
  rw [finrank_span_eq_card hli, Fintype.card_sum, Fintype.card_fin] at hdim
  omega

/-- Equivalent half-multiplicity form `m + 1 ≤ finrank K (maxGenEigenspace lam) / 2` when `lam`
admits two maximal Jordan chains of length `m + 1` with linearly independent terminal
eigenvectors. -/
theorem len_le_half_finrank_of_two_maximalChains {n : ℕ} {K : Type*} [Field K]
    {A : Matrix (Fin n) (Fin n) K} {lam : K} {v₀ w₀ : Fin n → K} {m : ℕ}
    (hv : IsMaximalJordanChain A lam v₀ m) (hw : IsMaximalJordanChain A lam w₀ m)
    (heig_ind : LinearIndependent K
      ![((A - algebraMap K (Matrix (Fin n) (Fin n) K) lam) ^ m) *ᵥ v₀,
        ((A - algebraMap K (Matrix (Fin n) (Fin n) K) lam) ^ m) *ᵥ w₀]) :
    m + 1 ≤ Module.finrank K (Module.End.maxGenEigenspace A.mulVecLin lam) / 2 := by
  have h2 := two_mul_len_le_finrank_of_two_maximalChains hv hw heig_ind
  omega

end Papers.arxiv_2203_00177
