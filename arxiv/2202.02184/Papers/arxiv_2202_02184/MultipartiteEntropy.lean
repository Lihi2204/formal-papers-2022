module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manideep Mamindlapally, Andreas Winter,
   "Singleton Bounds for Entanglement-Assisted Classical and Quantum Error Correcting Codes",
   arXiv:2202.02184, https://arxiv.org/abs/2202.02184, DOI:
   https://doi.org/10.1109/TIT.2023.3277808. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_02184.QuantumEntropy

/-!
# Multipartite subset-averaged quantum entropies (Lemmas 3 and 4)

This module formalizes subset marginals on `n`-party quantum systems `A^n = A_1 … A_n` (optionally
with an auxiliary system `Z`), proves quantum Han's inequality (`lemma_average_entropies_plain`
and `lemma_average_entropies_cond`, Lemma 3), and proves the Grassl–Huber–Winter entropy bound
for `d > n / 2 + 1` (`lemma_crazy_inequality`, Lemma 4) of Mamindlapally and Winter
(`arXiv:2202.02184`, Section 3).

## Main definitions

* `piSplitEquiv`: canonical splitting `((i : Fin n) → A i) ≃ ((i : I) → A i) × ((i : Iᶜ) → A i)`.
* `subsetMarginalPlain`, `subsetMarginalWithEnv`: reduced density matrices on `A_I` and `A_I Z`.
* `expectedSubsetEntropy`, `avgSubsetEntropy`, `avgSubsetCondEntropy`: uniformly averaged and
  normalized subset entropies `𝔼_{|I|=m} S(A_I)`, `s̄_m`, and `m⁻¹ 𝔼_{|I|=m} S(A_I | Z)`.

## Main results

* `lemma_average_entropies_cond`, `lemma_average_entropies_plain`: Lemma 3
  (`eq:average-plain`, `eq:average-conditional`).
* `lemma_crazy_inequality`: Lemma 4 (`eq:crazy-inequality`).
-/

public section

noncomputable section

namespace Papers.arxiv_2202_02184

open Finset Cslib.Quantum
open Matrix
open scoped ComplexOrder Kronecker MatrixOrder

section SubsetMarginals

variable {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]

/-- Canonical equivalence splitting a dependent product on `Fin n` into coordinates in `I`
and coordinates outside `I`. -/
@[expose] def piSplitEquiv (A : Fin n → Type*) (I : Finset (Fin n)) :
    ((i : Fin n) → A i) ≃
      (((i : {i : Fin n // i ∈ I}) → A i.1) × ((i : {i : Fin n // i ∉ I}) → A i.1)) where
  toFun x := (fun i => x i.1, fun i => x i.1)
  invFun p i := if h : i ∈ I then p.1 ⟨i, h⟩ else p.2 ⟨i, h⟩
  left_inv x := by
    funext i; by_cases h : i ∈ I <;> simp [h]
  right_inv p := by
    ext ⟨i, hi⟩
    · simp [hi]
    · simp [hi]

theorem piSplitEquiv_apply (A : Fin n → Type*) (I : Finset (Fin n)) (x : (i : Fin n) → A i) :
    piSplitEquiv A I x =
      (fun i : {i : Fin n // i ∈ I} => x i.1, fun i : {i : Fin n // i ∉ I} => x i.1) := rfl

theorem piSplitEquiv_symm_apply (A : Fin n → Type*) (I : Finset (Fin n))
    (p : ((i : {i : Fin n // i ∈ I}) → A i.1) × ((i : {i : Fin n // i ∉ I}) → A i.1))
    (i : Fin n) :
    (piSplitEquiv A I).symm p i = if h : i ∈ I then p.1 ⟨i, h⟩ else p.2 ⟨i, h⟩ := rfl

/-- Reduced density matrix on `A_I` obtained by tracing out `A_{Iᶜ}` from a state on `A^n`. -/
def subsetMarginalPlain (ρ : Matrix ((i : Fin n) → A i) ((i : Fin n) → A i) ℂ)
    (I : Finset (Fin n)) :
    Matrix ((i : {i : Fin n // i ∈ I}) → A i.1) ((i : {i : Fin n // i ∈ I}) → A i.1) ℂ :=
  Cslib.Quantum.partialTraceRight (Matrix.reindex (piSplitEquiv A I) (piSplitEquiv A I) ρ)

theorem subsetMarginalPlain_apply (ρ : Matrix ((i : Fin n) → A i) ((i : Fin n) → A i) ℂ)
    (I : Finset (Fin n)) (x₁ x₂ : (i : {i : Fin n // i ∈ I}) → A i.1) :
    subsetMarginalPlain ρ I x₁ x₂ =
      ∑ y : (i : {i : Fin n // i ∉ I}) → A i.1,
        ρ ((piSplitEquiv A I).symm (x₁, y)) ((piSplitEquiv A I).symm (x₂, y)) := by
  simp [subsetMarginalPlain, Cslib.Quantum.partialTraceRight_apply]

/-- Reduced density matrix on `A_I × Z` obtained by tracing out `A_{Iᶜ}` from a state on
`A^n × Z`. -/
def subsetMarginalWithEnv {Z : Type*}
    (ρ : Matrix (((i : Fin n) → A i) × Z) (((i : Fin n) → A i) × Z) ℂ) (I : Finset (Fin n)) :
    Matrix (((i : {i : Fin n // i ∈ I}) → A i.1) × Z)
      (((i : {i : Fin n // i ∈ I}) → A i.1) × Z) ℂ :=
  let e : (((i : Fin n) → A i) × Z) ≃
      ((((i : {i : Fin n // i ∈ I}) → A i.1) × Z) × ((i : {i : Fin n // i ∉ I}) → A i.1)) :=
    ((piSplitEquiv A I).prodCongr (Equiv.refl Z)).trans
      { toFun := fun ⟨⟨xI, xC⟩, z⟩ => ⟨⟨xI, z⟩, xC⟩
        invFun := fun ⟨⟨xI, z⟩, xC⟩ => ⟨⟨xI, xC⟩, z⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  Cslib.Quantum.partialTraceRight (Matrix.reindex e e ρ)

theorem subsetMarginalWithEnv_apply {Z : Type*}
    (ρ : Matrix (((i : Fin n) → A i) × Z) (((i : Fin n) → A i) × Z) ℂ) (I : Finset (Fin n))
    (p₁ p₂ : ((i : {i : Fin n // i ∈ I}) → A i.1) × Z) :
    subsetMarginalWithEnv ρ I p₁ p₂ =
      ∑ y : (i : {i : Fin n // i ∉ I}) → A i.1,
        ρ ((piSplitEquiv A I).symm (p₁.1, y), p₁.2)
          ((piSplitEquiv A I).symm (p₂.1, y), p₂.2) := by
  simp [subsetMarginalWithEnv, Cslib.Quantum.partialTraceRight_apply]

theorem isDensityMatrix_subsetMarginalPlain
    {ρ : Matrix ((i : Fin n) → A i) ((i : Fin n) → A i) ℂ} (hρ : IsDensityMatrix ρ)
    (I : Finset (Fin n)) : IsDensityMatrix (subsetMarginalPlain ρ I) :=
  (isDensityMatrix_reindex (piSplitEquiv A I) hρ).partialTraceRight

theorem isDensityMatrix_subsetMarginalWithEnv {Z : Type*} [Fintype Z]
    {ρ : Matrix (((i : Fin n) → A i) × Z) (((i : Fin n) → A i) × Z) ℂ} (hρ : IsDensityMatrix ρ)
    (I : Finset (Fin n)) : IsDensityMatrix (subsetMarginalWithEnv ρ I) :=
  (isDensityMatrix_reindex _ hρ).partialTraceRight

theorem partialTraceLeft_subsetMarginalWithEnv {Z : Type*}
    (ρ : Matrix (((i : Fin n) → A i) × Z) (((i : Fin n) → A i) × Z) ℂ) (I : Finset (Fin n)) :
    Cslib.Quantum.partialTraceLeft (subsetMarginalWithEnv ρ I) =
      Cslib.Quantum.partialTraceLeft ρ := by
  ext z₁ z₂
  simp only [Cslib.Quantum.partialTraceLeft_apply, subsetMarginalWithEnv_apply]
  rw [← (piSplitEquiv A I).symm.sum_comp (fun x => ρ (x, z₁) (x, z₂)), Fintype.sum_prod_type]

variable [∀ i, DecidableEq (A i)]

theorem subsetMarginalPlain_univ_entropy
    {ρ : Matrix ((i : Fin n) → A i) ((i : Fin n) → A i) ℂ} (hρ : ρ.IsHermitian) :
    Cslib.Quantum.vonNeumannEntropy (subsetMarginalPlain ρ Finset.univ) =
      Cslib.Quantum.vonNeumannEntropy ρ := by
  let e : ((i : Fin n) → A i) ≃ ((i : {i : Fin n // i ∈ (Finset.univ : Finset (Fin n))}) → A i.1) :=
    { toFun := fun x i => x i.1
      invFun := fun y i => y ⟨i, Finset.mem_univ i⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hEq : subsetMarginalPlain ρ Finset.univ = Matrix.reindex e e ρ := by
    ext y₁ y₂
    simp only [subsetMarginalPlain, Cslib.Quantum.partialTraceRight_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply]
    have huniq : Unique ((i : {i : Fin n // i ∉ (Finset.univ : Finset (Fin n))}) → A i.1) :=
      { default := fun i => (i.2 (Finset.mem_univ i.1)).elim
        uniq := fun f => funext fun i => (i.2 (Finset.mem_univ i.1)).elim }
    rw [Fintype.sum_unique]
    congr 1 <;> funext i <;> simp [piSplitEquiv, e]
  rw [hEq, vonNeumannEntropy_reindex e hρ]

theorem subsetMarginalPlain_empty_entropy
    {ρ : Matrix ((i : Fin n) → A i) ((i : Fin n) → A i) ℂ} (hρ : IsDensityMatrix ρ) :
    Cslib.Quantum.vonNeumannEntropy (subsetMarginalPlain ρ ∅) = 0 := by
  have huniq : Unique ((i : {i : Fin n // i ∈ (∅ : Finset (Fin n))}) → A i.1) :=
    { default := fun i => (Finset.notMem_empty i.1 i.2).elim
      uniq := fun f => funext fun i => (Finset.notMem_empty i.1 i.2).elim }
  have h1 : subsetMarginalPlain ρ ∅ = 1 := by
    ext x y
    have hx : x = default := huniq.uniq x
    have hy : y = default := huniq.uniq y
    subst hx hy
    have htr := (isDensityMatrix_subsetMarginalPlain hρ ∅).trace_eq_one
    rw [Matrix.trace, Fintype.sum_unique] at htr
    simpa [Matrix.one_apply] using htr
  have h1diag : (1 : Matrix ((i : {i : Fin n // i ∈ (∅ : Finset (Fin n))}) → A i.1) _ ℂ) =
      Matrix.diagonal fun _ => ((1 : ℝ) : ℂ) := by
    ext x y
    rw [huniq.uniq x, huniq.uniq y]
    simp
  rw [h1, h1diag, vonNeumannEntropy_diagonal]
  simp [Real.negMulLog]

theorem condEntropy_subsetMarginalWithEnv_empty {Z : Type*} [Fintype Z] [DecidableEq Z]
    {ρ : Matrix (((i : Fin n) → A i) × Z) (((i : Fin n) → A i) × Z) ℂ} (hρ : IsDensityMatrix ρ) :
    condEntropy (subsetMarginalWithEnv ρ ∅) = 0 := by
  rw [condEntropy_eq_sub, partialTraceLeft_subsetMarginalWithEnv]
  have huniq : Unique ((i : {i : Fin n // i ∈ (∅ : Finset (Fin n))}) → A i.1) :=
    { default := fun i => (Finset.notMem_empty i.1 i.2).elim
      uniq := fun f => funext fun i => (Finset.notMem_empty i.1 i.2).elim }
  let e : (((i : {i : Fin n // i ∈ (∅ : Finset (Fin n))}) → A i.1) × Z) ≃ Z :=
    Equiv.uniqueProd Z _
  have heq : Matrix.reindex e e (subsetMarginalWithEnv ρ ∅) =
      Cslib.Quantum.partialTraceLeft ρ := by
    rw [← partialTraceLeft_subsetMarginalWithEnv ρ ∅]
    ext z₁ z₂
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply,
      Cslib.Quantum.partialTraceLeft_apply, Fintype.sum_unique]
    rfl
  rw [← vonNeumannEntropy_reindex e
    (isDensityMatrix_subsetMarginalWithEnv hρ ∅).posSemidef.isHermitian, heq, sub_self]

private def splitOutsideEquiv {n : ℕ} {A : Fin n → Type*}
    {I S : Finset (Fin n)} {j : Fin n} (hj : j ∈ I) (hSI : S ⊆ I.erase j) :
    (((i : {i : Fin n // i ∈ (I.erase j) \ S}) → A i.1) × ((i : {i : Fin n // i ∉ I}) → A i.1)) ≃
      ((i : {i : Fin n // i ∉ insert j S}) → A i.1) where
  toFun := fun ⟨xR, w⟩ ⟨i, hi⟩ =>
    if hiI : i ∈ I then
      have hij : i ≠ j := fun h => hi (h ▸ Finset.mem_insert_self j S)
      have hiS : i ∉ S := fun h => hi (Finset.mem_insert_of_mem h)
      xR ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hij, hiI⟩, hiS⟩⟩
    else w ⟨i, hiI⟩
  invFun := fun w =>
    (fun ⟨i, hiR⟩ =>
      have h1 := Finset.mem_sdiff.mp hiR
      have hij : i ≠ j := (Finset.mem_erase.mp h1.1).1
      w ⟨i, fun h => (Finset.mem_insert.mp h).elim hij h1.2⟩,
     fun ⟨i, hiI⟩ => w ⟨i, fun h => (Finset.mem_insert.mp h).elim
       (fun heq => hiI (heq ▸ hj))
       (fun hS => hiI (Finset.erase_subset j I (hSI hS)))⟩)
  left_inv := fun ⟨xR, w⟩ => by
    refine Prod.ext ?_ ?_
    · funext ⟨i, hiR⟩
      have hiI : i ∈ I := Finset.erase_subset j I (Finset.mem_sdiff.mp hiR).1
      simp only [hiI, ↓reduceDIte]
    · funext ⟨i, hiI⟩; simp only [hiI, ↓reduceDIte]
  right_inv := fun w => by
    funext ⟨i, hi⟩
    by_cases hiI : i ∈ I <;> simp only [hiI, ↓reduceDIte]

private def splitInsertOutsideEquiv {n : ℕ} {A : Fin n → Type*}
    {S : Finset (Fin n)} {j : Fin n} (hjS : j ∉ S) :
    (A j × ((i : {i : Fin n // i ∉ insert j S}) → A i.1)) ≃
      ((i : {i : Fin n // i ∉ S}) → A i.1) where
  toFun := fun ⟨a, w⟩ ⟨i, hi⟩ =>
    if hij : i = j then hij ▸ a
    else w ⟨i, fun h => hi ((Finset.mem_insert.mp h).resolve_left hij)⟩
  invFun := fun w =>
    (w ⟨j, hjS⟩, fun ⟨i, hi⟩ => w ⟨i, fun h => hi (Finset.mem_insert_of_mem h)⟩)
  left_inv := fun ⟨a, w⟩ => by
    refine Prod.ext (by simp) ?_
    funext ⟨i, hi⟩
    have hij : i ≠ j := fun h => hi (h ▸ Finset.mem_insert_self j S)
    simp only [hij, ↓reduceDIte]
  right_inv := fun w => by
    funext ⟨i, hi⟩
    by_cases hij : i = j
    · subst hij; simp only [↓reduceDIte]
    · simp only [hij, ↓reduceDIte]

private def splitInsertEnvEquiv {n : ℕ} {A : Fin n → Type*} {Z : Type*}
    {S : Finset (Fin n)} {j : Fin n} (hjS : j ∉ S) :
    (A j × (((i : {i : Fin n // i ∈ S}) → A i.1) × Z)) ≃
      (((i : {i : Fin n // i ∈ insert j S}) → A i.1) × Z) where
  toFun := fun ⟨a, ⟨xS, z⟩⟩ =>
    (fun ⟨i, hi⟩ => if hij : i = j then hij ▸ a
      else xS ⟨i, (Finset.mem_insert.mp hi).resolve_left hij⟩, z)
  invFun := fun ⟨x, z⟩ =>
    (x ⟨j, Finset.mem_insert_self j S⟩,
      (fun i => x ⟨i.1, Finset.mem_insert_of_mem i.2⟩, z))
  left_inv := fun ⟨a, ⟨xS, z⟩⟩ => by
    refine Prod.ext (by simp) (Prod.ext ?_ rfl)
    funext ⟨i, hiS⟩
    have hij : i ≠ j := fun h => hjS (h ▸ hiS)
    simp only [hij, ↓reduceDIte]
  right_inv := fun ⟨x, z⟩ => by
    refine Prod.ext ?_ rfl
    funext ⟨i, hi⟩
    by_cases hij : i = j
    · subst hij; simp only [↓reduceDIte]
    · simp only [hij, ↓reduceDIte]

private theorem piSplit_insertEnv_eq {n : ℕ} {A : Fin n → Type*} {Z : Type*}
    {S : Finset (Fin n)} {j : Fin n} (hjS : j ∉ S)
    (a : A j) (xS : (i : {i : Fin n // i ∈ S}) → A i.1) (z : Z)
    (w : (i : {i : Fin n // i ∉ insert j S}) → A i.1) :
    (piSplitEquiv (A := A) (insert j S)).symm ((splitInsertEnvEquiv hjS (a, (xS, z))).1, w) =
      (piSplitEquiv (A := A) S).symm (xS, splitInsertOutsideEquiv hjS (a, w)) := by
  funext i
  by_cases hij : i = j
  · subst hij
    have hm : i ∈ insert i S := Finset.mem_insert_self i S
    simp only [piSplitEquiv, splitInsertEnvEquiv, splitInsertOutsideEquiv,
      Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, hm, hjS, ↓reduceDIte]
  · by_cases hiS : i ∈ S
    · have hm : i ∈ insert j S := Finset.mem_insert_of_mem hiS
      simp only [piSplitEquiv, splitInsertEnvEquiv, splitInsertOutsideEquiv,
        Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, hm, hij, hiS, ↓reduceDIte]
    · have hm : i ∉ insert j S := fun h => (Finset.mem_insert.mp h).elim hij hiS
      simp only [piSplitEquiv, splitInsertEnvEquiv, splitInsertOutsideEquiv,
        Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, hm, hij, hiS, ↓reduceDIte]

/-- Monotonicity of conditional marginal entropy increments under subset inclusion (from SSA):
if `S ⊆ I \ {j}` with `j ∈ I`, then
`S(A_I | Z) - S(A_{I \ {j}} | Z) ≤ S(A_{insert j S} | Z) - S(A_S | Z)`. -/
private theorem subset_condEntropy_sub_le_of_subset {Z : Type*} [Fintype Z] [DecidableEq Z]
    {ρ : Matrix (((i : Fin n) → A i) × Z) (((i : Fin n) → A i) × Z) ℂ} (hρ : IsDensityMatrix ρ)
    {I S : Finset (Fin n)} {j : Fin n} (hj : j ∈ I) (hSI : S ⊆ I.erase j) :
    condEntropy (subsetMarginalWithEnv ρ I) - condEntropy (subsetMarginalWithEnv ρ (I.erase j)) ≤
      condEntropy (subsetMarginalWithEnv ρ (insert j S)) -
        condEntropy (subsetMarginalWithEnv ρ S) := by
  have hjS : j ∉ S := fun h => (Finset.mem_erase.mp (hSI h)).1 rfl
  let R : Finset (Fin n) := (I.erase j) \ S
  have hdisj : Disjoint S R := Finset.disjoint_sdiff
  have hjR : j ∉ R := fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl
  -- Split `A_I × Z` as `A_j × ((A_S × Z) × A_R)`.
  let e : (((i : {i : Fin n // i ∈ I}) → A i.1) × Z) ≃
      (A j × ((((i : {i : Fin n // i ∈ S}) → A i.1) × Z) ×
        ((i : {i : Fin n // i ∈ R}) → A i.1))) :=
    { toFun := fun ⟨x, z⟩ =>
        (x ⟨j, hj⟩,
          ((fun i => x ⟨i.1, Finset.erase_subset j I (hSI i.2)⟩, z),
           fun i => x ⟨i.1, Finset.erase_subset j I (Finset.mem_sdiff.mp i.2).1⟩))
      invFun := fun ⟨a, ⟨⟨xS, z⟩, xR⟩⟩ =>
        (fun ⟨i, hi⟩ =>
          if hij : i = j then hij ▸ a
          else if hiS : i ∈ S then xS ⟨i, hiS⟩
          else xR ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hij, hi⟩, hiS⟩⟩, z)
      left_inv := fun ⟨x, z⟩ => by
        ext ⟨i, hi⟩
        · by_cases hij : i = j
          · subst hij; simp
          · by_cases hiS : i ∈ S <;> simp [hij, hiS]
        · rfl
      right_inv := fun ⟨a, ⟨⟨xS, z⟩, xR⟩⟩ => by
        refine Prod.ext (by simp) (Prod.ext (Prod.ext ?_ rfl) ?_)
        · funext ⟨i, hiS⟩
          have hij : i ≠ j := fun h => hjS (h ▸ hiS)
          simp [hij, hiS]
        · funext ⟨i, hiR⟩
          have h1 := Finset.mem_sdiff.mp hiR
          have hij : i ≠ j := (Finset.mem_erase.mp h1.1).1
          simp [hij, h1.2] }
  let σ := Matrix.reindex e e (subsetMarginalWithEnv ρ I)
  have hσ : IsDensityMatrix σ :=
    isDensityMatrix_reindex e (isDensityMatrix_subsetMarginalWithEnv hρ I)
  have hssa := condEntropy_le_partialTraceRight hσ.posSemidef
  -- Show `S(σ) = S(A_I Z)`.
  have hS_σ : Cslib.Quantum.vonNeumannEntropy σ =
      Cslib.Quantum.vonNeumannEntropy (subsetMarginalWithEnv ρ I) :=
    vonNeumannEntropy_reindex e (isDensityMatrix_subsetMarginalWithEnv hρ I).posSemidef.isHermitian
  -- Show `partialTraceLeft σ` is reindexed `subsetMarginalWithEnv ρ (I.erase j)`.
  let eL : (((i : {i : Fin n // i ∈ S}) → A i.1) × Z) × ((i : {i : Fin n // i ∈ R}) → A i.1) ≃
      (((i : {i : Fin n // i ∈ I.erase j}) → A i.1) × Z) :=
    { toFun := fun ⟨⟨xS, z⟩, xR⟩ =>
        (fun ⟨i, hi⟩ => if hiS : i ∈ S then xS ⟨i, hiS⟩
          else xR ⟨i, Finset.mem_sdiff.mpr ⟨hi, hiS⟩⟩, z)
      invFun := fun ⟨x, z⟩ =>
        ((fun i => x ⟨i.1, hSI i.2⟩, z), fun i => x ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩)
      left_inv := fun ⟨⟨xS, z⟩, xR⟩ => by
        refine Prod.ext (Prod.ext ?_ rfl) ?_
        · funext ⟨i, hiS⟩; simp [hiS]
        · funext ⟨i, hiR⟩; simp [(Finset.mem_sdiff.mp hiR).2]
      right_inv := fun ⟨x, z⟩ => by
        refine Prod.ext ?_ rfl
        funext ⟨i, hi⟩; by_cases hiS : i ∈ S <;> simp [hiS] }
  have hL_eq : Matrix.reindex eL eL (Cslib.Quantum.partialTraceLeft σ) =
      subsetMarginalWithEnv ρ (I.erase j) := by
    ext ⟨x₁, z₁⟩ ⟨x₂, z₂⟩
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Cslib.Quantum.partialTraceLeft_apply,
      σ, subsetMarginalWithEnv_apply]
    let eSum : (A j × ((i : {i : Fin n // i ∉ I}) → A i.1)) ≃
        ((i : {i : Fin n // i ∉ I.erase j}) → A i.1) :=
      { toFun := fun ⟨a, w⟩ ⟨i, hi⟩ =>
          if hij : i = j then hij ▸ a
          else w ⟨i, fun hI => hi (Finset.mem_erase.mpr ⟨hij, hI⟩)⟩
        invFun := fun w =>
          (w ⟨j, Finset.notMem_erase j I⟩,
           fun ⟨i, hi⟩ => w ⟨i, fun h => hi (Finset.erase_subset j I h)⟩)
        left_inv := fun ⟨a, w⟩ => by
          refine Prod.ext (by simp) ?_
          funext ⟨i, hi⟩
          have hij : i ≠ j := fun h => hi (h ▸ hj)
          simp [hij]
        right_inv := fun w => by
          funext ⟨i, hi⟩
          by_cases hij : i = j
          · subst hij; simp
          · simp [hij] }
    rw [← eSum.sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => sum_congr rfl fun w _ => ?_
    congr 1 <;> refine Prod.ext ?_ rfl <;> funext i <;>
      (by_cases hiI : i ∈ I
       · by_cases hij : i = j
         · subst hij; simp [piSplitEquiv, e, eL, eSum, hj]
         · by_cases hiS : i ∈ S <;> simp [piSplitEquiv, e, eL, eSum, hiI, hij, hiS]
       · have hij : i ≠ j := fun h => hiI (h ▸ hj)
         simp [piSplitEquiv, e, eL, eSum, hiI, hij])
  -- Show `partialTraceRight (reindex prodAssoc.symm σ)` equals reindexed `subsetMarginalWithEnv`.
  let eR := splitInsertEnvEquiv (A := A) (Z := Z) hjS
  let σR := Cslib.Quantum.partialTraceRight
    (Matrix.reindex (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm σ)
  have hR_eq : Matrix.reindex eR eR σR = subsetMarginalWithEnv ρ (insert j S) := by
    ext ⟨x₁, z₁⟩ ⟨x₂, z₂⟩
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, σR, σ, subsetMarginalWithEnv_apply,
      Cslib.Quantum.partialTraceRight_apply]
    let eSum := splitOutsideEquiv (A := A) hj hSI
    rw [← eSum.sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun xR _ => sum_congr rfl fun w _ => ?_
    congr 1 <;> refine Prod.ext ?_ rfl <;> funext i <;>
      (by_cases hiI : i ∈ I
       · by_cases hij : i = j
         · subst hij; simp [piSplitEquiv, e, eR, splitInsertEnvEquiv, eSum, splitOutsideEquiv, hj]
         · by_cases hiS : i ∈ S
           · simp [piSplitEquiv, e, eR, splitInsertEnvEquiv, eSum, splitOutsideEquiv, hiI, hij,
               hiS]
           · simp [piSplitEquiv, e, eR, splitInsertEnvEquiv, eSum, splitOutsideEquiv, hiI, hij,
               hiS]
       · have hij : i ≠ j := fun h => hiI (h ▸ hj)
         have hiS : i ∉ S := fun h => hiI (Finset.erase_subset j I (hSI h))
         simp [piSplitEquiv, e, eR, splitInsertEnvEquiv, eSum, splitOutsideEquiv, hiI, hij, hiS])
  have hRL_eq : Cslib.Quantum.partialTraceLeft σR = subsetMarginalWithEnv ρ S := by
    ext ⟨x₁, z₁⟩ ⟨x₂, z₂⟩
    have h1 : Cslib.Quantum.partialTraceLeft σR (x₁, z₁) (x₂, z₂) =
        ∑ a : A j, subsetMarginalWithEnv ρ (insert j S) (eR (a, (x₁, z₁))) (eR (a, (x₂, z₂))) := by
      rw [← hR_eq, Cslib.Quantum.partialTraceLeft_apply]
      refine sum_congr rfl fun a _ => ?_
      simp [Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [h1]
    simp only [subsetMarginalWithEnv_apply]
    let eSum2 := splitInsertOutsideEquiv (A := A) hjS
    rw [← eSum2.sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => sum_congr rfl fun w _ => ?_
    congr 1 <;> refine Prod.ext (piSplit_insertEnv_eq hjS a _ _ w) rfl
  have hS_L : Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceLeft σ) =
      Cslib.Quantum.vonNeumannEntropy (subsetMarginalWithEnv ρ (I.erase j)) := by
    rw [← hL_eq, vonNeumannEntropy_reindex eL hσ.partialTraceLeft.posSemidef.isHermitian]
  have hS_R : Cslib.Quantum.vonNeumannEntropy σR =
      Cslib.Quantum.vonNeumannEntropy (subsetMarginalWithEnv ρ (insert j S)) := by
    have hσR_h : σR.IsHermitian :=
      (isDensityMatrix_reindex _ hσ).partialTraceRight.posSemidef.isHermitian
    rw [← hR_eq, vonNeumannEntropy_reindex eR hσR_h]
  rw [condEntropy_eq_sub, condEntropy_eq_sub, hS_σ, hS_L, hS_R, hRL_eq] at hssa
  rw [condEntropy_eq_sub, condEntropy_eq_sub, condEntropy_eq_sub, condEntropy_eq_sub,
    partialTraceLeft_subsetMarginalWithEnv, partialTraceLeft_subsetMarginalWithEnv,
    partialTraceLeft_subsetMarginalWithEnv, partialTraceLeft_subsetMarginalWithEnv]
  linarith

/-- Quantum Han's inequality on a single fixed subset `I` of cardinality `k + 1`:
`k * S(A_I | Z) ≤ ∑_{j ∈ I} S(A_{I \ {j}} | Z)`. -/
private theorem han_step_fixed_subset {Z : Type*} [Fintype Z] [DecidableEq Z]
    {ρ : Matrix (((i : Fin n) → A i) × Z) (((i : Fin n) → A i) × Z) ℂ} (hρ : IsDensityMatrix ρ)
    (I : Finset (Fin n)) {k : ℕ} (hI : #I = k + 1) :
    (k : ℝ) * condEntropy (subsetMarginalWithEnv ρ I) ≤
      ∑ j ∈ I, condEntropy (subsetMarginalWithEnv ρ (I.erase j)) := by
  let e : Fin (k + 1) ≃ {i : Fin n // i ∈ I} := (Fintype.equivFinOfCardEq (by simp [hI])).symm
  let prefixSet (r : ℕ) : Finset (Fin n) :=
    (Finset.univ.filter fun t : Fin (k + 1) => t.1 < r).image fun t => (e t).1
  have hpref0 : prefixSet 0 = ∅ := by
    ext x; simp [prefixSet]
  have hpref_full : prefixSet (k + 1) = I := by
    ext x
    simp only [prefixSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨t, _, rfl⟩; exact (e t).2
    · intro hx; exact ⟨e.symm ⟨x, hx⟩, (e.symm ⟨x, hx⟩).2, by simp⟩
  have hpref_step (r : Fin (k + 1)) :
      prefixSet (r.1 + 1) = insert (e r).1 (prefixSet r.1) := by
    ext x
    simp only [prefixSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert]
    constructor
    · rintro ⟨t, ht, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | heq
      · exact Or.inr ⟨t, hlt, rfl⟩
      · left; exact congrArg (fun u => (e u).1) (Fin.ext heq)
    · rintro (rfl | ⟨t, ht, rfl⟩)
      · exact ⟨r, Nat.lt_succ_self _, rfl⟩
      · exact ⟨t, Nat.lt_succ_of_lt ht, rfl⟩
  have hpref_sub (r : Fin (k + 1)) : prefixSet r.1 ⊆ I.erase (e r).1 := by
    intro x hx
    simp only [prefixSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    refine Finset.mem_erase.mpr ⟨?_, (e t).2⟩
    intro heq
    have htr : t = r := e.injective (Subtype.ext heq)
    omega
  -- Telescope `S(A_I | Z) = ∑_{r : Fin (k + 1)} (S(A_{P_{r+1}} | Z) - S(A_{P_r} | Z))`.
  have htel : condEntropy (subsetMarginalWithEnv ρ I) =
      ∑ r : Fin (k + 1),
        (condEntropy (subsetMarginalWithEnv ρ (prefixSet (r.1 + 1))) -
          condEntropy (subsetMarginalWithEnv ρ (prefixSet r.1))) := by
    rw [Fin.sum_univ_eq_sum_range (fun r =>
      condEntropy (subsetMarginalWithEnv ρ (prefixSet (r + 1))) -
        condEntropy (subsetMarginalWithEnv ρ (prefixSet r))) (k + 1),
      Finset.sum_range_sub (fun r => condEntropy (subsetMarginalWithEnv ρ (prefixSet r))) (k + 1),
      hpref_full, hpref0, condEntropy_subsetMarginalWithEnv_empty hρ, sub_zero]
  have hbound :
      ∑ r : Fin (k + 1),
          (condEntropy (subsetMarginalWithEnv ρ I) -
            condEntropy (subsetMarginalWithEnv ρ (I.erase (e r).1))) ≤
        condEntropy (subsetMarginalWithEnv ρ I) := by
    conv_rhs => rw [htel]
    refine Finset.sum_le_sum fun r _ => ?_
    rw [hpref_step r]
    exact subset_condEntropy_sub_le_of_subset hρ (e r).2 (hpref_sub r)
  have hsum_er :
      ∑ r : Fin (k + 1), condEntropy (subsetMarginalWithEnv ρ (I.erase (e r).1)) =
        ∑ j ∈ I, condEntropy (subsetMarginalWithEnv ρ (I.erase j)) := by
    rw [← Finset.sum_coe_sort I (fun j => condEntropy (subsetMarginalWithEnv ρ (I.erase j)))]
    exact Fintype.sum_equiv e _ _ fun _ => rfl
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    hsum_er] at hbound
  have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  rw [hcast] at hbound
  linarith

/-! ### Subset-averaged entropies and Lemma 3 (`lemma:average-entropies`) -/

/-- Uniform expectation of `S(A_I)_ρ` over subsets `I ⊆ Fin n` of size `m`. -/
@[expose] def expectedSubsetEntropy
    (ρ : Matrix ((i : Fin n) → A i) ((i : Fin n) → A i) ℂ) (m : ℕ) : ℝ :=
  (Nat.choose n m : ℝ)⁻¹ *
    ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
      Cslib.Quantum.vonNeumannEntropy (subsetMarginalPlain ρ I)

theorem expectedSubsetEntropy_eq_avg
    (ρ : Matrix ((i : Fin n) → A i) ((i : Fin n) → A i) ℂ) (m : ℕ) :
    expectedSubsetEntropy ρ m = (Nat.choose n m : ℝ)⁻¹ *
      ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
        Cslib.Quantum.vonNeumannEntropy (subsetMarginalPlain ρ I) := rfl

/-- Normalized subset-averaged entropy `s̄_m = m⁻¹ 𝔼_{|I|=m} S(A_I)_ρ` (`eq:average-plain`). -/
@[expose] def avgSubsetEntropy
    (ρ : Matrix ((i : Fin n) → A i) ((i : Fin n) → A i) ℂ) (m : ℕ) : ℝ :=
  (m : ℝ)⁻¹ * expectedSubsetEntropy ρ m

theorem avgSubsetEntropy_eq_inv_mul
    (ρ : Matrix ((i : Fin n) → A i) ((i : Fin n) → A i) ℂ) (m : ℕ) :
    avgSubsetEntropy ρ m = (m : ℝ)⁻¹ * expectedSubsetEntropy ρ m := rfl

/-- Normalized subset-averaged conditional entropy `m⁻¹ 𝔼_{|I|=m} S(A_I | Z)_ρ`
(`eq:average-conditional`). -/
@[expose] def avgSubsetCondEntropy {Z : Type*} [Fintype Z] [DecidableEq Z]
    (ρ : Matrix (((i : Fin n) → A i) × Z) (((i : Fin n) → A i) × Z) ℂ) (m : ℕ) : ℝ :=
  (m : ℝ)⁻¹ * ((Nat.choose n m : ℝ)⁻¹ *
    ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
      condEntropy (subsetMarginalWithEnv ρ I))

/-- One-step inequality of Lemma 3 (conditional version). -/
private theorem avgSubsetCondEntropy_succ_le {Z : Type*} [Fintype Z] [DecidableEq Z]
    {ρ : Matrix (((i : Fin n) → A i) × Z) (((i : Fin n) → A i) × Z) ℂ} (hρ : IsDensityMatrix ρ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k + 1 ≤ n) :
    avgSubsetCondEntropy ρ (k + 1) ≤ avgSubsetCondEntropy ρ k := by
  have hsum :
      (k : ℝ) * ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard (k + 1),
          condEntropy (subsetMarginalWithEnv ρ I) ≤
        ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard (k + 1),
          ∑ j ∈ I, condEntropy (subsetMarginalWithEnv ρ (I.erase j)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun I hI =>
      han_step_fixed_subset hρ I (Finset.mem_powersetCard.mp hI).2
  -- Double count pairs `(I, j)` with `#I = k + 1, j ∈ I` as `(J, j)` with `#J = k, j ∉ J`.
  have hdouble :
      ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard (k + 1),
          ∑ j ∈ I, condEntropy (subsetMarginalWithEnv ρ (I.erase j)) =
        ((n - k : ℕ) : ℝ) * ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          condEntropy (subsetMarginalWithEnv ρ J) := by
    have hbij :
        ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard (k + 1),
            ∑ j ∈ I, condEntropy (subsetMarginalWithEnv ρ (I.erase j)) =
          ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            ∑ _j ∈ Jᶜ, condEntropy (subsetMarginalWithEnv ρ J) := by
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ => ⟨p.1.erase p.2, p.2⟩) ?_ ?_ ?_ ?_
      · rintro ⟨I, j⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and,
          Finset.mem_compl] at hp ⊢
        refine ⟨?_, Finset.notMem_erase j I⟩
        rw [Finset.card_erase_of_mem hp.2, hp.1]; omega
      · rintro ⟨I₁, j₁⟩ hp₁ ⟨I₂, j₂⟩ hp₂ heq
        simp only [Sigma.mk.inj_iff] at heq
        obtain ⟨hE, rfl⟩ := heq
        simp only [Finset.mem_sigma] at hp₁ hp₂
        have hI : I₁ = I₂ := by
          rw [← Finset.insert_erase hp₁.2, ← Finset.insert_erase hp₂.2, hE]
        subst hI; rfl
      · rintro ⟨J, j⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and,
          Finset.mem_compl] at hp
        refine ⟨⟨insert j J, j⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and,
            Finset.mem_insert_self, and_true]
          rw [Finset.card_insert_of_notMem hp.2, hp.1]
        · simp [Finset.erase_insert hp.2]
      · rintro ⟨I, j⟩ _; rfl
    rw [hbij, Finset.mul_sum]
    refine sum_congr rfl fun J hJ => ?_
    rw [Finset.sum_const, Finset.card_compl, Fintype.card_fin, (Finset.mem_powersetCard.mp hJ).2,
      nsmul_eq_mul]
  rw [hdouble] at hsum
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hc1_pos : (0 : ℝ) < Nat.choose n (k + 1) := Nat.cast_pos.mpr (Nat.choose_pos hkn)
  have hc0_pos : (0 : ℝ) < Nat.choose n k := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hbinom : (k + 1) * Nat.choose n (k + 1) = (n - k) * Nat.choose n k := by
    have h1 := Nat.choose_succ_right_eq n k
    linarith
  have hbinomR : ((k + 1 : ℕ) : ℝ) * (Nat.choose n (k + 1) : ℝ) =
      ((n - k : ℕ) : ℝ) * (Nat.choose n k : ℝ) := by exact_mod_cast hbinom
  rw [avgSubsetCondEntropy, avgSubsetCondEntropy]
  have hdenom : 0 < (k : ℝ) * ((k + 1 : ℕ) : ℝ) * (Nat.choose n (k + 1) : ℝ) *
      (Nat.choose n k : ℝ) := by positivity
  have hdiv := div_le_div_of_nonneg_right hsum hdenom.le
  have hL : (k : ℝ) * (∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard (k + 1),
        condEntropy (subsetMarginalWithEnv ρ I)) /
      ((k : ℝ) * ((k + 1 : ℕ) : ℝ) * (Nat.choose n (k + 1) : ℝ) * (Nat.choose n k : ℝ)) =
      (((k + 1 : ℕ) : ℝ)⁻¹ * ((Nat.choose n (k + 1) : ℝ)⁻¹ *
        ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard (k + 1),
          condEntropy (subsetMarginalWithEnv ρ I))) / (Nat.choose n k : ℝ) := by
    field_simp [hk_pos.ne', hk1_pos.ne', hc1_pos.ne', hc0_pos.ne']
  have hR : ((n - k : ℕ) : ℝ) * (∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        condEntropy (subsetMarginalWithEnv ρ J)) /
      ((k : ℝ) * ((k + 1 : ℕ) : ℝ) * (Nat.choose n (k + 1) : ℝ) * (Nat.choose n k : ℝ)) =
      ((k : ℝ)⁻¹ * ((Nat.choose n k : ℝ)⁻¹ *
        ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          condEntropy (subsetMarginalWithEnv ρ J))) / (Nat.choose n k : ℝ) := by
    field_simp [hk_pos.ne', hk1_pos.ne', hc1_pos.ne', hc0_pos.ne']
    linear_combination -(∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      condEntropy (subsetMarginalWithEnv ρ J)) * hbinomR
  rw [hL, hR] at hdiv
  exact (div_le_div_iff_of_pos_right hc0_pos).mp hdiv

/-- **Lemma 3, conditional part** (`main.tex:448-449`).
For any `(n + 1)`-party state `ρ` on `A^n Z` and `1 ≤ μ ≤ m ≤ n`,
`m⁻¹ 𝔼_{|I|=m} S(A_I | Z)_ρ ≤ μ⁻¹ 𝔼_{|J|=μ} S(A_J | Z)_ρ`. -/
theorem lemma_average_entropies_cond {Z : Type*} [Fintype Z] [DecidableEq Z]
    {ρ : Matrix (((i : Fin n) → A i) × Z) (((i : Fin n) → A i) × Z) ℂ} (hρ : IsDensityMatrix ρ)
    {μ m : ℕ} (hμ : 1 ≤ μ) (hμm : μ ≤ m) (hmn : m ≤ n) :
    avgSubsetCondEntropy ρ m ≤ avgSubsetCondEntropy ρ μ := by
  induction m, hμm using Nat.le_induction with
  | base => exact le_rfl
  | succ k hμk ih =>
    exact (avgSubsetCondEntropy_succ_le hρ (hμ.trans hμk) hmn).trans (ih (by omega))

/-- **Lemma 3, plain part** (`main.tex:443-446`).
For any `n`-party state `ρ` on `A^n` and `1 ≤ μ ≤ m ≤ n`,
`s̄_m := m⁻¹ 𝔼_{|I|=m} S(A_I)_ρ ≤ μ⁻¹ 𝔼_{|J|=μ} S(A_J)_ρ =: s̄_μ`. -/
theorem lemma_average_entropies_plain
    {ρ : Matrix ((i : Fin n) → A i) ((i : Fin n) → A i) ℂ} (hρ : IsDensityMatrix ρ)
    {μ m : ℕ} (hμ : 1 ≤ μ) (hμm : μ ≤ m) (hmn : m ≤ n) :
    avgSubsetEntropy ρ m ≤ avgSubsetEntropy ρ μ := by
  let e : ((i : Fin n) → A i) ≃ (((i : Fin n) → A i) × Unit) := (Equiv.prodPUnit _).symm
  let ρU := Matrix.reindex e e ρ
  have hρU : IsDensityMatrix ρU := isDensityMatrix_reindex e hρ
  have hcond := lemma_average_entropies_cond hρU hμ hμm hmn
  have hmatch (k : ℕ) : avgSubsetCondEntropy ρU k = avgSubsetEntropy ρ k := by
    rw [avgSubsetCondEntropy, avgSubsetEntropy, expectedSubsetEntropy]
    congr 2
    refine sum_congr rfl fun I _ => ?_
    rw [condEntropy_eq_sub]
    have hL : Cslib.Quantum.vonNeumannEntropy
        (Cslib.Quantum.partialTraceLeft (subsetMarginalWithEnv ρU I)) = 0 := by
      have h1 : Cslib.Quantum.partialTraceLeft (subsetMarginalWithEnv ρU I) = 1 := by
        ext ⟨⟩ ⟨⟩
        have htr := (isDensityMatrix_subsetMarginalWithEnv hρU I).partialTraceLeft.trace_eq_one
        simpa [Matrix.trace] using htr
      have h1d : (1 : Matrix Unit Unit ℂ) = Matrix.diagonal fun _ => ((1 : ℝ) : ℂ) := by
        ext ⟨⟩ ⟨⟩; simp
      rw [h1, h1d, vonNeumannEntropy_diagonal]; simp [Real.negMulLog]
    have hS : Cslib.Quantum.vonNeumannEntropy (subsetMarginalWithEnv ρU I) =
        Cslib.Quantum.vonNeumannEntropy (subsetMarginalPlain ρ I) := by
      let eI : (((i : {i : Fin n // i ∈ I}) → A i.1) × Unit) ≃
          ((i : {i : Fin n // i ∈ I}) → A i.1) := Equiv.prodPUnit _
      have hre : Matrix.reindex eI eI (subsetMarginalWithEnv ρU I) = subsetMarginalPlain ρ I := by
        ext x y
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, subsetMarginalWithEnv,
          subsetMarginalPlain, Cslib.Quantum.partialTraceRight_apply, ρU]
        rfl
      rw [← hre, vonNeumannEntropy_reindex eI
        (isDensityMatrix_subsetMarginalWithEnv hρU I).posSemidef.isHermitian]
    rw [hS, hL, sub_zero]
  rw [hmatch m, hmatch μ] at hcond
  exact hcond

/-! ### Lemma 4 (`lemma:crazy-inequality`) -/

/-- Weak monotonicity for three pairwise disjoint coordinate subsets `K, J, J'` of `Fin n`:
`0 ≤ (S(A_{K ∪ J}) - S(A_J)) + (S(A_{K ∪ J'}) - S(A_{J'}))`. -/
private theorem subset_weakMonotonicity
    {ρ : Matrix ((i : Fin n) → A i) ((i : Fin n) → A i) ℂ} (hρ : IsDensityMatrix ρ)
    {K J J' : Finset (Fin n)} (hKJ : Disjoint K J) (hKJ' : Disjoint K J')
    (hJJ' : Disjoint J J') :
    0 ≤ (Cslib.Quantum.vonNeumannEntropy (subsetMarginalPlain ρ (K ∪ J)) -
          Cslib.Quantum.vonNeumannEntropy (subsetMarginalPlain ρ J)) +
        (Cslib.Quantum.vonNeumannEntropy (subsetMarginalPlain ρ (K ∪ J')) -
          Cslib.Quantum.vonNeumannEntropy (subsetMarginalPlain ρ J')) := by
  let U := (K ∪ J) ∪ J'
  let e : ((i : {i : Fin n // i ∈ U}) → A i.1) ≃
      ((((i : {i : Fin n // i ∈ K}) → A i.1) × ((i : {i : Fin n // i ∈ J}) → A i.1)) ×
        ((i : {i : Fin n // i ∈ J'}) → A i.1)) :=
    { toFun := fun x =>
        ((fun i => x ⟨i.1, Finset.mem_union_left J' (Finset.mem_union_left J i.2)⟩,
          fun i => x ⟨i.1, Finset.mem_union_left J' (Finset.mem_union_right K i.2)⟩),
         fun i => x ⟨i.1, Finset.mem_union_right (K ∪ J) i.2⟩)
      invFun := fun ⟨⟨xK, xJ⟩, xJ'⟩ ⟨i, hi⟩ =>
        if hK : i ∈ K then xK ⟨i, hK⟩
        else if hJ : i ∈ J then xJ ⟨i, hJ⟩
        else xJ' ⟨i, (Finset.mem_union.mp hi).resolve_left (by simp [hK, hJ])⟩
      left_inv := fun x => by
        funext ⟨i, hi⟩
        by_cases hK : i ∈ K
        · simp [hK]
        · by_cases hJ : i ∈ J <;> simp [hK, hJ]
      right_inv := fun ⟨⟨xK, xJ⟩, xJ'⟩ => by
        refine Prod.ext (Prod.ext ?_ ?_) ?_
        · funext ⟨i, hi⟩; simp [hi]
        · funext ⟨i, hi⟩
          have hnK : i ∉ K := Finset.disjoint_right.mp hKJ hi
          simp [hnK, hi]
        · funext ⟨i, hi⟩
          have hnK : i ∉ K := Finset.disjoint_right.mp hKJ' hi
          have hnJ : i ∉ J := Finset.disjoint_right.mp hJJ' hi
          simp [hnK, hnJ] }
  let σ := Matrix.reindex e e (subsetMarginalPlain ρ U)
  have hσ : IsDensityMatrix σ :=
    isDensityMatrix_reindex e (isDensityMatrix_subsetMarginalPlain hρ U)
  have hwm := weakMonotonicity hσ
  let mkUnionEquiv (S : Finset (Fin n)) (hKS : Disjoint K S) :
      (((i : {i : Fin n // i ∈ K}) → A i.1) × ((i : {i : Fin n // i ∈ S}) → A i.1)) ≃
        ((i : {i : Fin n // i ∈ K ∪ S}) → A i.1) :=
    { toFun := fun ⟨xK, xS⟩ ⟨i, hi⟩ =>
        if hK : i ∈ K then xK ⟨i, hK⟩ else xS ⟨i, (Finset.mem_union.mp hi).resolve_left hK⟩
      invFun := fun x =>
        (fun i => x ⟨i.1, Finset.mem_union_left S i.2⟩,
         fun i => x ⟨i.1, Finset.mem_union_right K i.2⟩)
      left_inv := fun ⟨xK, xS⟩ => by
        refine Prod.ext (funext fun ⟨i, hi⟩ => by simp [hi])
          (funext fun ⟨i, hi⟩ => by simp [Finset.disjoint_right.mp hKS hi])
      right_inv := fun x => funext fun ⟨i, hi⟩ => by by_cases hK : i ∈ K <;> simp [hK] }
  let mkTraceLeft {S : Finset (Fin n)} (hKS : Disjoint K S)
      {τ : Matrix (((i : {i : Fin n // i ∈ K}) → A i.1) × ((i : {i : Fin n // i ∈ S}) → A i.1))
          (((i : {i : Fin n // i ∈ K}) → A i.1) × ((i : {i : Fin n // i ∈ S}) → A i.1)) ℂ}
      (hEq : Matrix.reindex (mkUnionEquiv S hKS) (mkUnionEquiv S hKS) τ =
        subsetMarginalPlain ρ (K ∪ S)) :
      Cslib.Quantum.partialTraceLeft τ = subsetMarginalPlain ρ S := by
    ext x₁ x₂
    have h1 : Cslib.Quantum.partialTraceLeft τ x₁ x₂ =
        ∑ xK : (i : {i : Fin n // i ∈ K}) → A i.1,
          subsetMarginalPlain ρ (K ∪ S) (mkUnionEquiv S hKS (xK, x₁))
            (mkUnionEquiv S hKS (xK, x₂)) := by
      rw [← hEq, Cslib.Quantum.partialTraceLeft_apply]
      exact sum_congr rfl fun xK _ => by simp [Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [h1]
    simp only [subsetMarginalPlain_apply]
    let eW : (((i : {i : Fin n // i ∈ K}) → A i.1) × ((i : {i : Fin n // i ∉ K ∪ S}) → A i.1)) ≃
        ((i : {i : Fin n // i ∉ S}) → A i.1) :=
      { toFun := fun ⟨xK, w⟩ ⟨i, hi⟩ =>
          if hK : i ∈ K then xK ⟨i, hK⟩ else w ⟨i, by simp [hK, hi]⟩
        invFun := fun w =>
          (fun ⟨i, hi⟩ => w ⟨i, Finset.disjoint_left.mp hKS hi⟩,
           fun ⟨i, hi⟩ => w ⟨i, fun hS => hi (Finset.mem_union_right K hS)⟩)
        left_inv := fun ⟨xK, w⟩ => by
          refine Prod.ext (funext fun ⟨i, hi⟩ => by simp [hi]) (funext fun ⟨i, hi⟩ => ?_)
          have hnK : i ∉ K := fun h => hi (Finset.mem_union_left S h)
          simp [hnK]
        right_inv := fun w => funext fun ⟨i, hi⟩ => by by_cases hK : i ∈ K <;> simp [hK] }
    rw [← eW.sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun xK _ => sum_congr rfl fun w _ => ?_
    congr 1 <;> funext i <;>
      (by_cases hK : i ∈ K
       · simp [piSplitEquiv, mkUnionEquiv, eW, hK, Finset.disjoint_left.mp hKS hK]
       · by_cases hS : i ∈ S <;> simp [piSplitEquiv, mkUnionEquiv, eW, hK, hS])
  let eKJ := mkUnionEquiv J hKJ
  have hKJ_eq : Matrix.reindex eKJ eKJ (Cslib.Quantum.partialTraceRight σ) =
      subsetMarginalPlain ρ (K ∪ J) := by
    ext x₁ x₂
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Cslib.Quantum.partialTraceRight_apply,
      σ, subsetMarginalPlain_apply]
    let eW : (((i : {i : Fin n // i ∈ J'}) → A i.1) × ((i : {i : Fin n // i ∉ U}) → A i.1)) ≃
        ((i : {i : Fin n // i ∉ K ∪ J}) → A i.1) :=
      { toFun := fun ⟨xJ', w⟩ ⟨i, hi⟩ =>
          if hJ' : i ∈ J' then xJ' ⟨i, hJ'⟩
          else w ⟨i, fun hU => (Finset.mem_union.mp hU).elim hi hJ'⟩
        invFun := fun w =>
          (fun ⟨i, hi⟩ => w ⟨i, fun h => (Finset.mem_union.mp h).elim
            (fun hK => Finset.disjoint_left.mp hKJ' hK hi)
            (fun hJ => Finset.disjoint_left.mp hJJ' hJ hi)⟩,
           fun ⟨i, hi⟩ => w ⟨i, fun h => hi (Finset.mem_union_left J' h)⟩)
        left_inv := fun ⟨xJ', w⟩ => by
          refine Prod.ext (funext fun ⟨i, hi⟩ => by simp [hi]) (funext fun ⟨i, hi⟩ => ?_)
          have hnJ' : i ∉ J' := fun h => hi (Finset.mem_union_right (K ∪ J) h)
          simp [hnJ']
        right_inv := fun w => funext fun ⟨i, hi⟩ => by by_cases hJ' : i ∈ J' <;> simp [hJ'] }
    rw [← eW.sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun xJ' _ => sum_congr rfl fun w _ => ?_
    congr 1 <;> funext i <;>
      (by_cases hK : i ∈ K
       · simp [piSplitEquiv, e, eKJ, mkUnionEquiv, eW, U, hK]
       · by_cases hJ : i ∈ J
         · simp [piSplitEquiv, e, eKJ, mkUnionEquiv, eW, U, hK, hJ]
         · by_cases hJ' : i ∈ J' <;>
             simp [piSplitEquiv, e, eKJ, mkUnionEquiv, eW, U, hK, hJ, hJ'])
  have hJ_eq : Cslib.Quantum.partialTraceLeft (Cslib.Quantum.partialTraceRight σ) =
      subsetMarginalPlain ρ J := mkTraceLeft hKJ hKJ_eq
  let eSwap := (Equiv.prodAssoc ((i : {i : Fin n // i ∈ K}) → A i.1)
      ((i : {i : Fin n // i ∈ J}) → A i.1) ((i : {i : Fin n // i ∈ J'}) → A i.1)).trans
    (((Equiv.refl _).prodCongr (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm)
  let σ2 := Cslib.Quantum.partialTraceRight (Matrix.reindex eSwap eSwap σ)
  let eKJ' := mkUnionEquiv J' hKJ'
  have hKJ'_eq : Matrix.reindex eKJ' eKJ' σ2 = subsetMarginalPlain ρ (K ∪ J') := by
    ext x₁ x₂
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, σ2, σ,
      Cslib.Quantum.partialTraceRight_apply, subsetMarginalPlain_apply]
    let eW : (((i : {i : Fin n // i ∈ J}) → A i.1) × ((i : {i : Fin n // i ∉ U}) → A i.1)) ≃
        ((i : {i : Fin n // i ∉ K ∪ J'}) → A i.1) :=
      { toFun := fun ⟨xJ, w⟩ ⟨i, hi⟩ =>
          if hJ : i ∈ J then xJ ⟨i, hJ⟩
          else w ⟨i, fun hU => (Finset.mem_union.mp hU).elim
            (fun h1 => (Finset.mem_union.mp h1).elim
              (fun hK => hi (Finset.mem_union_left J' hK)) hJ)
            (fun h2 => hi (Finset.mem_union_right K h2))⟩
        invFun := fun w =>
          (fun ⟨i, hi⟩ => w ⟨i, fun h => (Finset.mem_union.mp h).elim
            (fun hK => Finset.disjoint_left.mp hKJ hK hi)
            (fun hJ' => Finset.disjoint_left.mp hJJ' hi hJ')⟩,
           fun ⟨i, hi⟩ => w ⟨i, fun h => (Finset.mem_union.mp h).elim
            (fun hK => hi (Finset.mem_union_left J' (Finset.mem_union_left J hK)))
            (fun hJ' => hi (Finset.mem_union_right (K ∪ J) hJ'))⟩)
        left_inv := fun ⟨xJ, w⟩ => by
          refine Prod.ext (funext fun ⟨i, hi⟩ => by simp [hi]) (funext fun ⟨i, hi⟩ => ?_)
          have hnJ : i ∉ J := fun h => hi (Finset.mem_union_left J' (Finset.mem_union_right K h))
          simp [hnJ]
        right_inv := fun w => funext fun ⟨i, hi⟩ => by by_cases hJ : i ∈ J <;> simp [hJ] }
    rw [← eW.sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun xJ _ => sum_congr rfl fun w _ => ?_
    congr 1 <;> funext i <;>
      (by_cases hK : i ∈ K
       · simp [piSplitEquiv, e, eSwap, eKJ', mkUnionEquiv, eW, U, hK]
       · by_cases hJ : i ∈ J
         · simp [piSplitEquiv, e, eSwap, eKJ', mkUnionEquiv, eW, U, hK, hJ,
             Finset.disjoint_left.mp hJJ' hJ]
         · by_cases hJ' : i ∈ J' <;>
             simp [piSplitEquiv, e, eSwap, eKJ', mkUnionEquiv, eW, U, hK, hJ, hJ'])
  have hJ'_eq : Cslib.Quantum.partialTraceLeft σ2 = subsetMarginalPlain ρ J' :=
    mkTraceLeft hKJ' hKJ'_eq
  have hS1 : Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceRight σ) =
      Cslib.Quantum.vonNeumannEntropy (subsetMarginalPlain ρ (K ∪ J)) := by
    rw [← hKJ_eq, vonNeumannEntropy_reindex eKJ hσ.partialTraceRight.posSemidef.isHermitian]
  have hS2 : Cslib.Quantum.vonNeumannEntropy σ2 =
      Cslib.Quantum.vonNeumannEntropy (subsetMarginalPlain ρ (K ∪ J')) := by
    have hσ2 : IsDensityMatrix σ2 := (isDensityMatrix_reindex eSwap hσ).partialTraceRight
    rw [← hKJ'_eq, vonNeumannEntropy_reindex eKJ' hσ2.posSemidef.isHermitian]
  rw [condEntropy_eq_sub, condEntropy_eq_sub] at hwm
  change 0 ≤ (Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceRight σ) -
      Cslib.Quantum.vonNeumannEntropy
        (Cslib.Quantum.partialTraceLeft (Cslib.Quantum.partialTraceRight σ))) +
    (Cslib.Quantum.vonNeumannEntropy σ2 -
      Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceLeft σ2)) at hwm
  rw [hS1, hJ_eq, hS2, hJ'_eq] at hwm
  exact hwm

/-- **Lemma 4** (`main.tex:457-502`).
Consider an `n`-party system `A^n = A_1 … A_n` with local dimensions `|A_i| = q`, a density matrix
`ρ` on `A^n`, and `d` with `n / 2 + 1 < d ≤ n + 1` (i.e. `n + 2 < 2 * d` and `d ≤ n + 1`).
Defining `t` by `(n - 2d + 2) t = 𝔼_{|J|=n+1-d} S(A_J) - 𝔼_{|I|=d-1} S(A_I)`, we have
`0 ≤ t ≤ s̄_{d-1} ≤ log₂ q` and
`S(A^n) ≤ 𝔼_{|J|=n+1-d} S(A_J) + (d - 1) t`. -/
theorem lemma_crazy_inequality {q : ℕ} (hcard : ∀ i : Fin n, Fintype.card (A i) = q)
    {ρ : Matrix ((i : Fin n) → A i) ((i : Fin n) → A i) ℂ} (hρ : IsDensityMatrix ρ)
    {d : ℕ} (hd_gt : n + 2 < 2 * d) (hd_le : d ≤ n + 1) :
    let t := (expectedSubsetEntropy ρ (n + 1 - d) - expectedSubsetEntropy ρ (d - 1)) /
      ((n : ℝ) - 2 * d + 2)
    0 ≤ t ∧ t ≤ avgSubsetEntropy ρ (d - 1) ∧ avgSubsetEntropy ρ (d - 1) ≤ Real.logb 2 q ∧
      Cslib.Quantum.vonNeumannEntropy ρ ≤
        expectedSubsetEntropy ρ (n + 1 - d) + ((d - 1 : ℕ) : ℝ) * t := by
  intro t
  have hneg : (n : ℝ) - 2 * d + 2 < 0 := by
    have : (n : ℝ) + 2 < 2 * (d : ℝ) := by exact_mod_cast hd_gt
    linarith
  have hd1_pos : 1 ≤ d - 1 := by omega
  have hd1_le_n : d - 1 ≤ n := by omega
  have hnd_le : n + 1 - d ≤ d - 1 := by omega
  -- Upper bound `s̄_{d-1} ≤ log₂ q`.
  have hsbar_le_log : avgSubsetEntropy ρ (d - 1) ≤ Real.logb 2 q := by
    rw [avgSubsetEntropy, expectedSubsetEntropy]
    have hcard_I (I : Finset (Fin n)) (hI : #I = d - 1) :
        Cslib.Quantum.vonNeumannEntropy (subsetMarginalPlain ρ I) ≤
          ((d - 1 : ℕ) : ℝ) * Real.logb 2 q := by
      have hub := vonNeumannEntropy_le_logb_card (isDensityMatrix_subsetMarginalPlain hρ I)
      have hprod : Fintype.card ((i : {i : Fin n // i ∈ I}) → A i.1) = q ^ (d - 1) := by
        rw [Fintype.card_pi]
        simp_rw [hcard]
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, hI]
      rw [hprod, Nat.cast_pow, Real.logb_pow] at hub
      exact hub
    have hsum_le : ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard (d - 1),
          Cslib.Quantum.vonNeumannEntropy (subsetMarginalPlain ρ I) ≤
        (Nat.choose n (d - 1) : ℝ) * (((d - 1 : ℕ) : ℝ) * Real.logb 2 q) := by
      calc
        ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard (d - 1),
            Cslib.Quantum.vonNeumannEntropy (subsetMarginalPlain ρ I)
            ≤ ∑ _I ∈ (Finset.univ : Finset (Fin n)).powersetCard (d - 1),
                ((d - 1 : ℕ) : ℝ) * Real.logb 2 q :=
              Finset.sum_le_sum fun I hI => hcard_I I (Finset.mem_powersetCard.mp hI).2
        _ = (Nat.choose n (d - 1) : ℝ) * (((d - 1 : ℕ) : ℝ) * Real.logb 2 q) := by
              simp [Finset.card_powersetCard, Fintype.card_fin]
    have hc_pos : (0 : ℝ) < Nat.choose n (d - 1) := Nat.cast_pos.mpr (Nat.choose_pos hd1_le_n)
    have hd1R : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 : (Nat.choose n (d - 1) : ℝ)⁻¹ *
        ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard (d - 1),
          Cslib.Quantum.vonNeumannEntropy (subsetMarginalPlain ρ I) ≤
        ((d - 1 : ℕ) : ℝ) * Real.logb 2 q := by
      calc
        _ ≤ (Nat.choose n (d - 1) : ℝ)⁻¹ *
            ((Nat.choose n (d - 1) : ℝ) * (((d - 1 : ℕ) : ℝ) * Real.logb 2 q)) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hc_pos.le)
        _ = ((d - 1 : ℕ) : ℝ) * Real.logb 2 q := inv_mul_cancel_left₀ hc_pos.ne' _
    calc
      (((d - 1 : ℕ) : ℝ))⁻¹ * ((Nat.choose n (d - 1) : ℝ)⁻¹ *
          ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard (d - 1),
            Cslib.Quantum.vonNeumannEntropy (subsetMarginalPlain ρ I))
          ≤ (((d - 1 : ℕ) : ℝ))⁻¹ * (((d - 1 : ℕ) : ℝ) * Real.logb 2 q) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hd1R.le)
      _ = Real.logb 2 q := inv_mul_cancel_left₀ hd1R.ne' _
  -- Handle the boundary case `d = n + 1` separately (all `n` systems erased).
  rcases eq_or_lt_of_le hd_le with rfl | hd_lt
  · have h0 : expectedSubsetEntropy ρ (n + 1 - (n + 1)) = 0 := by
      simp only [Nat.sub_self, expectedSubsetEntropy, Nat.choose_zero_right, Nat.cast_one, inv_one,
        one_mul, Finset.powersetCard_zero, Finset.sum_singleton]
      exact subsetMarginalPlain_empty_entropy hρ
    have hn_ent : expectedSubsetEntropy ρ (n + 1 - 1) = Cslib.Quantum.vonNeumannEntropy ρ := by
      simp only [Nat.add_sub_cancel, expectedSubsetEntropy, Nat.choose_self, Nat.cast_one, inv_one,
        one_mul]
      have hpow : (Finset.univ : Finset (Fin n)).powersetCard n = {Finset.univ} := by
        simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin n))
      rw [hpow, Finset.sum_singleton]
      exact subsetMarginalPlain_univ_entropy hρ.posSemidef.isHermitian
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have ht_eq : t = Cslib.Quantum.vonNeumannEntropy ρ / n := by
      dsimp only [t]
      rw [h0, hn_ent]
      have hden : (n : ℝ) - 2 * ((n + 1 : ℕ) : ℝ) + 2 = -(n : ℝ) := by push_cast; ring
      rw [hden, zero_sub, neg_div_neg_eq]
    have hsbar_eq : avgSubsetEntropy ρ (n + 1 - 1) = Cslib.Quantum.vonNeumannEntropy ρ / n := by
      rw [avgSubsetEntropy, hn_ent, Nat.add_sub_cancel, div_eq_inv_mul]
    refine ⟨?_, ?_, hsbar_le_log, ?_⟩
    · rw [ht_eq]; exact div_nonneg (vonNeumannEntropy_nonneg hρ) hn_pos.le
    · rw [ht_eq, hsbar_eq]
    · rw [h0, zero_add, ht_eq, Nat.add_sub_cancel, mul_div_cancel₀ _ hn_pos.ne']
  -- Main case: `n / 2 + 1 < d ≤ n`, so `1 ≤ n + 1 - d < d - 1 < n`.
  have hnd_pos : 1 ≤ n + 1 - d := by omega
  -- Part 1: `0 ≤ t`, i.e. `𝔼_{|J|=n+1-d} S(A_J) ≤ 𝔼_{|I|=d-1} S(A_I)` via weak monotonicity.
  have hE_le : expectedSubsetEntropy ρ (n + 1 - d) ≤ expectedSubsetEntropy ρ (d - 1) := by
    have hpair_nonneg :
        0 ≤ ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard (d - 1),
            ∑ J' ∈ I.powersetCard (n + 1 - d),
              ((Cslib.Quantum.vonNeumannEntropy (subsetMarginalPlain ρ I) -
                Cslib.Quantum.vonNeumannEntropy (subsetMarginalPlain ρ J')) +
               (Cslib.Quantum.vonNeumannEntropy (subsetMarginalPlain ρ J'ᶜ) -
                Cslib.Quantum.vonNeumannEntropy (subsetMarginalPlain ρ Iᶜ))) := by
      refine Finset.sum_nonneg fun I hI => Finset.sum_nonneg fun J' hJ' => ?_
      have hJ'sub : J' ⊆ I := (Finset.mem_powersetCard.mp hJ').1
      let K := I \ J'
      have hKJ' : Disjoint K J' := Finset.sdiff_disjoint
      have hKIc : Disjoint K Iᶜ :=
        Disjoint.mono_left Finset.sdiff_subset disjoint_compl_right
      have hJ'Ic : Disjoint J' Iᶜ :=
        Disjoint.mono_left hJ'sub disjoint_compl_right
      have hU1 : K ∪ J' = I := Finset.sdiff_union_of_subset hJ'sub
      have hU2 : K ∪ Iᶜ = J'ᶜ := by
        ext x
        simp only [K, Finset.mem_union, Finset.mem_sdiff, Finset.mem_compl]
        constructor
        · rintro (⟨_, hn⟩ | hn)
          · exact hn
          · exact fun h => hn (hJ'sub h)
        · intro hn
          by_cases hxI : x ∈ I
          · exact Or.inl ⟨hxI, hn⟩
          · exact Or.inr hxI
      have hwm := subset_weakMonotonicity hρ hKJ' hKIc hJ'Ic
      rw [hU1, hU2] at hwm
      linarith
    -- Evaluate each of the four sums by symmetry / complement involution.
    have hsum_I :
        ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard (d - 1),
          ∑ _J' ∈ I.powersetCard (n + 1 - d),
            Cslib.Quantum.vonNeumannEntropy (subsetMarginalPlain ρ I) =
        (Nat.choose (d - 1) (n + 1 - d) : ℝ) *
          ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard (d - 1),
            Cslib.Quantum.vonNeumannEntropy (subsetMarginalPlain ρ I) := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun I hI => ?_
      rw [Finset.sum_const, Finset.card_powersetCard, (Finset.mem_powersetCard.mp hI).2,
        nsmul_eq_mul]
    have hsum_Ic :
        ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard (d - 1),
          ∑ _J' ∈ I.powersetCard (n + 1 - d),
            Cslib.Quantum.vonNeumannEntropy (subsetMarginalPlain ρ Iᶜ) =
        (Nat.choose (d - 1) (n + 1 - d) : ℝ) *
          ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard (n + 1 - d),
            Cslib.Quantum.vonNeumannEntropy (subsetMarginalPlain ρ J) := by
      have h1 :
          ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard (d - 1),
            ∑ _J' ∈ I.powersetCard (n + 1 - d),
              Cslib.Quantum.vonNeumannEntropy (subsetMarginalPlain ρ Iᶜ) =
          (Nat.choose (d - 1) (n + 1 - d) : ℝ) *
            ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard (d - 1),
              Cslib.Quantum.vonNeumannEntropy (subsetMarginalPlain ρ Iᶜ) := by
        rw [Finset.mul_sum]
        refine sum_congr rfl fun I hI => ?_
        rw [Finset.sum_const, Finset.card_powersetCard, (Finset.mem_powersetCard.mp hI).2,
          nsmul_eq_mul]
      rw [h1]
      congr 1
      refine Finset.sum_bij (fun I _ => Iᶜ) ?_ ?_ ?_ ?_
      · intro I hI
        simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at hI ⊢
        rw [Finset.card_compl, Fintype.card_fin, hI]; omega
      · intro I₁ _ I₂ _ h; exact compl_inj_iff.mp h
      · intro J hJ
        refine ⟨Jᶜ, ?_, compl_compl J⟩
        simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at hJ ⊢
        rw [Finset.card_compl, Fintype.card_fin, hJ]; omega
      · intro _ _; rfl
    -- Involution `(I, J') ↦ (J'ᶜ, Iᶜ)` swaps `(I, J')` with `(J'ᶜ, Iᶜ)` on the pair set!
    have hinv :
        ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard (d - 1),
          ∑ J' ∈ I.powersetCard (n + 1 - d),
            (Cslib.Quantum.vonNeumannEntropy (subsetMarginalPlain ρ J'ᶜ) -
              Cslib.Quantum.vonNeumannEntropy (subsetMarginalPlain ρ J')) =
        ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard (d - 1),
          ∑ _J' ∈ I.powersetCard (n + 1 - d),
            (Cslib.Quantum.vonNeumannEntropy (subsetMarginalPlain ρ I) -
              Cslib.Quantum.vonNeumannEntropy (subsetMarginalPlain ρ Iᶜ)) := by
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ => ⟨p.2ᶜ, p.1ᶜ⟩) ?_ ?_ ?_ ?_
      · rintro ⟨I, J'⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hp ⊢
        refine ⟨by rw [Finset.card_compl, Fintype.card_fin, hp.2.2]; omega,
          Finset.compl_subset_compl.mpr hp.2.1,
          by rw [Finset.card_compl, Fintype.card_fin, hp.1]; omega⟩
      · rintro ⟨I₁, J₁⟩ _ ⟨I₂, J₂⟩ _ heq
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
        have hJ := compl_inj_iff.mp heq.1
        have hI := compl_inj_iff.mp heq.2
        subst hI hJ; rfl
      · rintro ⟨I, J'⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hp
        refine ⟨⟨J'ᶜ, Iᶜ⟩, ?_, by simp⟩
        simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and]
        refine ⟨by rw [Finset.card_compl, Fintype.card_fin, hp.2.2]; omega,
          Finset.compl_subset_compl.mpr hp.2.1,
          by rw [Finset.card_compl, Fintype.card_fin, hp.1]; omega⟩
      · rintro ⟨I, J'⟩ _; dsimp only; rw [compl_compl]
    have hrearr :
        ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard (d - 1),
          ∑ J' ∈ I.powersetCard (n + 1 - d),
            ((Cslib.Quantum.vonNeumannEntropy (subsetMarginalPlain ρ I) -
              Cslib.Quantum.vonNeumannEntropy (subsetMarginalPlain ρ J')) +
             (Cslib.Quantum.vonNeumannEntropy (subsetMarginalPlain ρ J'ᶜ) -
              Cslib.Quantum.vonNeumannEntropy (subsetMarginalPlain ρ Iᶜ))) =
        2 * (Nat.choose (d - 1) (n + 1 - d) : ℝ) *
          (∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard (d - 1),
              Cslib.Quantum.vonNeumannEntropy (subsetMarginalPlain ρ I) -
            ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard (n + 1 - d),
              Cslib.Quantum.vonNeumannEntropy (subsetMarginalPlain ρ J)) := by
      have hsplit : ∀ I J',
          (Cslib.Quantum.vonNeumannEntropy (subsetMarginalPlain ρ I) -
            Cslib.Quantum.vonNeumannEntropy (subsetMarginalPlain ρ J')) +
           (Cslib.Quantum.vonNeumannEntropy (subsetMarginalPlain ρ J'ᶜ) -
            Cslib.Quantum.vonNeumannEntropy (subsetMarginalPlain ρ Iᶜ)) =
          (Cslib.Quantum.vonNeumannEntropy (subsetMarginalPlain ρ I) -
            Cslib.Quantum.vonNeumannEntropy (subsetMarginalPlain ρ Iᶜ)) +
           (Cslib.Quantum.vonNeumannEntropy (subsetMarginalPlain ρ J'ᶜ) -
            Cslib.Quantum.vonNeumannEntropy (subsetMarginalPlain ρ J')) := fun _ _ => by ring
      simp_rw [hsplit]
      rw [Finset.sum_congr rfl fun I _ => Finset.sum_add_distrib, Finset.sum_add_distrib, hinv]
      have hsub :
          ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard (d - 1),
            ∑ _J' ∈ I.powersetCard (n + 1 - d),
              (Cslib.Quantum.vonNeumannEntropy (subsetMarginalPlain ρ I) -
                Cslib.Quantum.vonNeumannEntropy (subsetMarginalPlain ρ Iᶜ)) =
          (Nat.choose (d - 1) (n + 1 - d) : ℝ) *
            (∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard (d - 1),
                Cslib.Quantum.vonNeumannEntropy (subsetMarginalPlain ρ I) -
              ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard (n + 1 - d),
                Cslib.Quantum.vonNeumannEntropy (subsetMarginalPlain ρ J)) := by
        simp_rw [Finset.sum_sub_distrib]
        rw [hsum_I, hsum_Ic, mul_sub]
      rw [hsub]
      ring
    rw [hrearr] at hpair_nonneg
    have hch_pos : (0 : ℝ) < Nat.choose (d - 1) (n + 1 - d) :=
      Nat.cast_pos.mpr (Nat.choose_pos hnd_le)
    have hsum_le :
        ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard (n + 1 - d),
          Cslib.Quantum.vonNeumannEntropy (subsetMarginalPlain ρ J) ≤
        ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard (d - 1),
          Cslib.Quantum.vonNeumannEntropy (subsetMarginalPlain ρ I) := by nlinarith
    have hsym : Nat.choose n (n + 1 - d) = Nat.choose n (d - 1) := by
      have h := Nat.choose_symm hd1_le_n
      rwa [show n - (d - 1) = n + 1 - d by omega] at h
    rw [expectedSubsetEntropy, expectedSubsetEntropy, hsym]
    exact mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (Nat.cast_nonneg _))
  have ht_nonneg : 0 ≤ t := div_nonneg_of_nonpos (by linarith) hneg.le
  -- Part 2: `t ≤ s̄_{d-1}` from Lemma 3 (`s̄_{d-1} ≤ s̄_{n+1-d}`).
  have ht_le_sbar : t ≤ avgSubsetEntropy ρ (d - 1) := by
    have hhan := lemma_average_entropies_plain hρ hnd_pos hnd_le hd1_le_n
    have hnd_posR : (0 : ℝ) < ((n + 1 - d : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 : ((n + 1 - d : ℕ) : ℝ) * avgSubsetEntropy ρ (d - 1) ≤
        expectedSubsetEntropy ρ (n + 1 - d) := by
      have hmul := mul_le_mul_of_nonneg_left hhan hnd_posR.le
      conv_rhs at hmul => rw [avgSubsetEntropy]
      rwa [mul_inv_cancel_left₀ hnd_posR.ne'] at hmul
    have hd1_posR : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2 : ((d - 1 : ℕ) : ℝ) * avgSubsetEntropy ρ (d - 1) =
        expectedSubsetEntropy ρ (d - 1) := by
      rw [avgSubsetEntropy, mul_inv_cancel_left₀ hd1_posR.ne']
    have hcast : ((n + 1 - d : ℕ) : ℝ) - ((d - 1 : ℕ) : ℝ) = (n : ℝ) - 2 * d + 2 := by
      have hA : ((n + 1 - d : ℕ) : ℝ) = (n : ℝ) + 1 - (d : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have hB : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      linarith
    have h3 : ((n : ℝ) - 2 * d + 2) * avgSubsetEntropy ρ (d - 1) ≤
        expectedSubsetEntropy ρ (n + 1 - d) - expectedSubsetEntropy ρ (d - 1) := by
      rw [← hcast, sub_mul]; linarith
    have ht_mul : ((n : ℝ) - 2 * d + 2) * t =
        expectedSubsetEntropy ρ (n + 1 - d) - expectedSubsetEntropy ρ (d - 1) :=
      mul_div_cancel₀ _ hneg.ne
    nlinarith
  -- Part 3: `S(A^n) ≤ 𝔼_{|J|=n+1-d} S(A_J) + (d - 1) t` via Lemma 3 (conditional) on `I = Jᶜ`.
  have hmain : Cslib.Quantum.vonNeumannEntropy ρ ≤
      expectedSubsetEntropy ρ (n + 1 - d) + ((d - 1 : ℕ) : ℝ) * t := by
    let k := 2 * (d - 1) - n
    have hk_pos : 1 ≤ k := by omega
    have hk_le : k ≤ d - 1 := by omega
    -- Reindex `ρ` to constant local spaces `Fin q` so subset reindexings are non-dependent.
    let eCoord (i : Fin n) : A i ≃ Fin q := Fintype.equivFinOfCardEq (hcard i)
    let eQ : ((i : Fin n) → A i) ≃ (Fin n → Fin q) :=
      { toFun := fun x i => eCoord i (x i)
        invFun := fun y i => (eCoord i).symm (y i)
        left_inv := fun x => funext fun i => (eCoord i).symm_apply_apply (x i)
        right_inv := fun y => funext fun i => (eCoord i).apply_symm_apply (y i) }
    let ρQ : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ := Matrix.reindex eQ eQ ρ
    have hρQ : IsDensityMatrix ρQ := isDensityMatrix_reindex eQ hρ
    have hS_ρQ : Cslib.Quantum.vonNeumannEntropy ρQ = Cslib.Quantum.vonNeumannEntropy ρ :=
      vonNeumannEntropy_reindex eQ hρ.posSemidef.isHermitian
    have hS_subQ (S : Finset (Fin n)) :
        Cslib.Quantum.vonNeumannEntropy (subsetMarginalPlain (A := fun _ => Fin q) ρQ S) =
          Cslib.Quantum.vonNeumannEntropy (subsetMarginalPlain ρ S) := by
      let eS : ((i : {i : Fin n // i ∈ S}) → A i.1) ≃ ({i : Fin n // i ∈ S} → Fin q) :=
        { toFun := fun x i => eCoord i.1 (x i)
          invFun := fun y i => (eCoord i.1).symm (y i)
          left_inv := fun x => funext fun i => (eCoord i.1).symm_apply_apply (x i)
          right_inv := fun y => funext fun i => (eCoord i.1).apply_symm_apply (y i) }
      let eSC : ((i : {i : Fin n // i ∉ S}) → A i.1) ≃ ({i : Fin n // i ∉ S} → Fin q) :=
        { toFun := fun x i => eCoord i.1 (x i)
          invFun := fun y i => (eCoord i.1).symm (y i)
          left_inv := fun x => funext fun i => (eCoord i.1).symm_apply_apply (x i)
          right_inv := fun y => funext fun i => (eCoord i.1).apply_symm_apply (y i) }
      have heq : Matrix.reindex eS eS (subsetMarginalPlain ρ S) =
          subsetMarginalPlain (A := fun _ => Fin q) ρQ S := by
        ext y₁ y₂
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, subsetMarginalPlain_apply, ρQ]
        refine Fintype.sum_equiv eSC _ _ fun w => ?_
        congr 1 <;> funext i <;> by_cases hi : i ∈ S <;> simp [piSplitEquiv, eQ, eS, eSC, hi]
      rw [← heq, vonNeumannEntropy_reindex eS
        (isDensityMatrix_subsetMarginalPlain hρ S).posSemidef.isHermitian]
    -- For each fixed `J` of size `n + 1 - d`, apply Lemma 3 (conditional) to `A_{Jᶜ}` given `A_J`.
    have hfixed (J : Finset (Fin n)) (hJ : #J = n + 1 - d) :
        Cslib.Quantum.vonNeumannEntropy ρ -
          Cslib.Quantum.vonNeumannEntropy (subsetMarginalPlain ρ J) ≤
        (((d - 1 : ℕ) : ℝ) / (k : ℝ)) *
          ((Nat.choose (d - 1) k : ℝ)⁻¹ *
            ∑ K ∈ Jᶜ.powersetCard k,
              (Cslib.Quantum.vonNeumannEntropy (subsetMarginalPlain ρ (K ∪ J)) -
                Cslib.Quantum.vonNeumannEntropy (subsetMarginalPlain ρ J))) := by
      rw [← hS_ρQ, ← hS_subQ J]
      simp_rw [← hS_subQ]
      have hJc : #Jᶜ = d - 1 := by rw [Finset.card_compl, Fintype.card_fin, hJ]; omega
      let eI : Fin (d - 1) ≃ {i : Fin n // i ∈ Jᶜ} :=
        (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hJc])).symm
      let Z := {i : Fin n // i ∈ J} → Fin q
      let eTot : (Fin n → Fin q) ≃ ((Fin (d - 1) → Fin q) × Z) :=
        { toFun := fun x => (fun r => x (eI r).1, fun i => x i.1)
          invFun := fun ⟨y, z⟩ i =>
            if hiJ : i ∈ J then z ⟨i, hiJ⟩ else y (eI.symm ⟨i, Finset.mem_compl.mpr hiJ⟩)
          left_inv := fun x => funext fun i => by
            by_cases hiJ : i ∈ J <;> simp [hiJ]
          right_inv := fun ⟨y, z⟩ => Prod.ext
            (funext fun r => by simp [Finset.mem_compl.mp (eI r).2])
            (funext fun ⟨i, hiJ⟩ => by simp [hiJ]) }
      let ρ' := Matrix.reindex eTot eTot ρQ
      have hρ' : IsDensityMatrix ρ' := isDensityMatrix_reindex eTot hρQ
      have hhan := lemma_average_entropies_cond (A := fun _ : Fin (d - 1) => Fin q) hρ'
        hk_pos hk_le le_rfl
      have hS2_base : Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceLeft ρ') =
          Cslib.Quantum.vonNeumannEntropy (subsetMarginalPlain (A := fun _ => Fin q) ρQ J) := by
        congr 1
        ext z₁ z₂
        simp only [Cslib.Quantum.partialTraceLeft_apply, subsetMarginalPlain_apply,
          Matrix.reindex_apply, Matrix.submatrix_apply, ρ']
        let eC : (Fin (d - 1) → Fin q) ≃ ({i : Fin n // i ∉ J} → Fin q) :=
          { toFun := fun y ⟨i, hi⟩ => y (eI.symm ⟨i, Finset.mem_compl.mpr hi⟩)
            invFun := fun w r => w ⟨(eI r).1, Finset.mem_compl.mp (eI r).2⟩
            left_inv := fun y => funext fun r => by simp
            right_inv := fun w => funext fun ⟨i, hi⟩ => by simp }
        refine Fintype.sum_equiv eC _ _ fun y => ?_
        congr 1
      have hLHS : avgSubsetCondEntropy (A := fun _ : Fin (d - 1) => Fin q) ρ' (d - 1) =
          (((d - 1 : ℕ) : ℝ))⁻¹ *
            (Cslib.Quantum.vonNeumannEntropy ρQ -
              Cslib.Quantum.vonNeumannEntropy
                (subsetMarginalPlain (A := fun _ => Fin q) ρQ J)) := by
        rw [avgSubsetCondEntropy]
        simp only [Nat.choose_self, Nat.cast_one, inv_one, one_mul]
        have hpow : (Finset.univ : Finset (Fin (d - 1))).powersetCard (d - 1) = {Finset.univ} := by
          simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin (d - 1)))
        rw [hpow, Finset.sum_singleton, condEntropy_eq_sub, partialTraceLeft_subsetMarginalWithEnv,
          hS2_base]
        congr 2
        let eU : ({r : Fin (d - 1) // r ∈ (Finset.univ : Finset (Fin (d - 1)))} → Fin q) ≃
            (Fin (d - 1) → Fin q) :=
          { toFun := fun f r => f ⟨r, Finset.mem_univ r⟩
            invFun := fun f r => f r.1
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        let eFull : (({r : Fin (d - 1) // r ∈ (Finset.univ : Finset (Fin (d - 1)))} → Fin q) × Z) ≃
            (Fin n → Fin q) :=
          (eU.prodCongr (Equiv.refl Z)).trans eTot.symm
        have heq : Matrix.reindex eFull eFull
            (subsetMarginalWithEnv (A := fun _ : Fin (d - 1) => Fin q) ρ' Finset.univ) = ρQ := by
          ext x₁ x₂
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply, subsetMarginalWithEnv_apply, ρ']
          have huniq : Unique ({r : Fin (d - 1) //
              r ∉ (Finset.univ : Finset (Fin (d - 1)))} → Fin q) :=
            { default := fun r => (r.2 (Finset.mem_univ r.1)).elim
              uniq := fun f => funext fun r => (r.2 (Finset.mem_univ r.1)).elim }
          rw [Fintype.sum_unique]
          have hinv (x : Fin n → Fin q) :
              eTot.symm ((piSplitEquiv (fun _ : Fin (d - 1) => Fin q) Finset.univ).symm
                ((eFull.symm x).1, default), (eFull.symm x).2) = x := by
            have h1 : (piSplitEquiv (fun _ : Fin (d - 1) => Fin q) Finset.univ).symm
                ((eFull.symm x).1, default) = (eTot x).1 := by
              funext r; simp [piSplitEquiv, eFull, eU]
            rw [h1]; exact eTot.symm_apply_apply x
          rw [hinv x₁, hinv x₂]
        rw [← heq, vonNeumannEntropy_reindex eFull
          (isDensityMatrix_subsetMarginalWithEnv hρ' Finset.univ).posSemidef.isHermitian]
      have hRHS : avgSubsetCondEntropy (A := fun _ : Fin (d - 1) => Fin q) ρ' k =
          (k : ℝ)⁻¹ * ((Nat.choose (d - 1) k : ℝ)⁻¹ *
            ∑ K ∈ Jᶜ.powersetCard k,
              (Cslib.Quantum.vonNeumannEntropy
                  (subsetMarginalPlain (A := fun _ => Fin q) ρQ (K ∪ J)) -
                Cslib.Quantum.vonNeumannEntropy
                  (subsetMarginalPlain (A := fun _ => Fin q) ρQ J))) := by
        rw [avgSubsetCondEntropy]
        congr 2
        refine Finset.sum_bij (fun T _ => T.image fun r => (eI r).1) ?_ ?_ ?_ ?_
        · intro T hT
          simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at hT
          refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
          · intro x hx
            obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
            exact (eI r).2
          · rw [Finset.card_image_of_injective T (fun a b h => eI.injective (Subtype.ext h)), hT]
        · intro T₁ _ T₂ _ h
          ext r
          have hmem := Finset.ext_iff.mp h (eI r).1
          simp only [Finset.mem_image] at hmem
          constructor
          · intro hr
            obtain ⟨r', hr', heq⟩ := hmem.mp ⟨r, hr, rfl⟩
            rwa [show r = r' from eI.injective (Subtype.ext heq.symm)]
          · intro hr
            obtain ⟨r', hr', heq⟩ := hmem.mpr ⟨r, hr, rfl⟩
            rwa [show r = r' from eI.injective (Subtype.ext heq.symm)]
        · intro K hK
          obtain ⟨hKsub, hKcard⟩ := Finset.mem_powersetCard.mp hK
          let T : Finset (Fin (d - 1)) := Finset.univ.filter fun r => (eI r).1 ∈ K
          have himg : T.image (fun r => (eI r).1) = K := by
            ext x
            simp only [T, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun ⟨r, hr, h⟩ => h ▸ hr,
              fun hx => ⟨eI.symm ⟨x, hKsub hx⟩, by simpa using hx, by simp⟩⟩
          refine ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, himg⟩
          rw [← Finset.card_image_of_injective T (fun a b h => eI.injective (Subtype.ext h)),
            himg, hKcard]
        · intro T _
          let K := T.image fun r => (eI r).1
          rw [condEntropy_eq_sub, partialTraceLeft_subsetMarginalWithEnv, hS2_base]
          congr 1
          let eKJ : (({r : Fin (d - 1) // r ∈ T} → Fin q) × Z) ≃
              ({i : Fin n // i ∈ K ∪ J} → Fin q) :=
            { toFun := fun ⟨xT, z⟩ ⟨i, hi⟩ =>
                if hiJ : i ∈ J then z ⟨i, hiJ⟩
                else xT ⟨eI.symm ⟨i, Finset.mem_compl.mpr hiJ⟩, by
                  have hiK : i ∈ K := (Finset.mem_union.mp hi).resolve_right hiJ
                  obtain ⟨r, hr, hri⟩ := Finset.mem_image.mp hiK
                  have : eI.symm ⟨i, Finset.mem_compl.mpr hiJ⟩ = r :=
                    eI.injective (Subtype.ext (by simpa using hri.symm))
                  rwa [this]⟩
              invFun := fun x =>
                (fun ⟨r, hr⟩ => x ⟨(eI r).1, Finset.mem_union_left J
                  (Finset.mem_image_of_mem _ hr)⟩,
                 fun ⟨i, hiJ⟩ => x ⟨i, Finset.mem_union_right K hiJ⟩)
              left_inv := fun ⟨xT, z⟩ => Prod.ext
                (funext fun ⟨r, hr⟩ => by simp [Finset.mem_compl.mp (eI r).2])
                (funext fun ⟨i, hiJ⟩ => by simp [hiJ])
              right_inv := fun x => funext fun ⟨i, hi⟩ => by
                by_cases hiJ : i ∈ J <;> simp [hiJ] }
          have heq : Matrix.reindex eKJ eKJ
              (subsetMarginalWithEnv (A := fun _ : Fin (d - 1) => Fin q) ρ' T) =
              subsetMarginalPlain (A := fun _ => Fin q) ρQ (K ∪ J) := by
            ext x₁ x₂
            simp only [Matrix.reindex_apply, Matrix.submatrix_apply, subsetMarginalWithEnv_apply,
              subsetMarginalPlain_apply, ρ']
            let eC : ({r : Fin (d - 1) // r ∉ T} → Fin q) ≃
                ({i : Fin n // i ∉ K ∪ J} → Fin q) :=
              { toFun := fun w ⟨i, hi⟩ =>
                  have hiJ : i ∉ J := fun h => hi (Finset.mem_union_right K h)
                  w ⟨eI.symm ⟨i, Finset.mem_compl.mpr hiJ⟩, fun hr =>
                    hi (Finset.mem_union_left J (Finset.mem_image.mpr ⟨_, hr, by simp⟩))⟩
                invFun := fun w ⟨r, hr⟩ =>
                  w ⟨(eI r).1, fun h => (Finset.mem_union.mp h).elim
                    (fun hK => by
                      obtain ⟨r', hr', heq⟩ := Finset.mem_image.mp hK
                      exact hr (eI.injective (Subtype.ext heq) ▸ hr'))
                    (Finset.mem_compl.mp (eI r).2)⟩
                left_inv := fun w => funext fun ⟨r, hr⟩ => by simp
                right_inv := fun w => funext fun ⟨i, hi⟩ => by simp }
            refine Fintype.sum_equiv eC _ _ fun w => ?_
            have harg (x : {i : Fin n // i ∈ K ∪ J} → Fin q) :
                eTot.symm ((piSplitEquiv (fun _ : Fin (d - 1) => Fin q) T).symm
                  ((eKJ.symm x).1, w), (eKJ.symm x).2) =
                (piSplitEquiv (fun _ : Fin n => Fin q) (K ∪ J)).symm (x, eC w) := by
              funext i
              by_cases hiJ : i ∈ J
              · simp [piSplitEquiv, eTot, eKJ, hiJ]
              · by_cases hiK : i ∈ K
                · have hT : eI.symm ⟨i, Finset.mem_compl.mpr hiJ⟩ ∈ T := by
                    obtain ⟨r, hr, hri⟩ := Finset.mem_image.mp hiK
                    have : eI.symm ⟨i, Finset.mem_compl.mpr hiJ⟩ = r :=
                      eI.injective (Subtype.ext (by simpa using hri.symm))
                    rwa [this]
                  simp [piSplitEquiv, eTot, eKJ, hiJ, hiK, hT]
                · have hnT : eI.symm ⟨i, Finset.mem_compl.mpr hiJ⟩ ∉ T := fun hr =>
                    hiK (Finset.mem_image.mpr ⟨_, hr, by simp⟩)
                  simp [piSplitEquiv, eTot, eC, hiJ, hiK, hnT]
            rw [harg x₁, harg x₂]
          rw [← heq, vonNeumannEntropy_reindex eKJ
            (isDensityMatrix_subsetMarginalWithEnv hρ' T).posSemidef.isHermitian]
      rw [hLHS, hRHS] at hhan
      have hd1R : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hmul := mul_le_mul_of_nonneg_left hhan hd1R.le
      rw [mul_inv_cancel_left₀ hd1R.ne'] at hmul
      rwa [div_eq_mul_inv, mul_assoc]
    -- Average `hfixed` over all `J` of size `n + 1 - d`.
    have havg :
        Cslib.Quantum.vonNeumannEntropy ρ - expectedSubsetEntropy ρ (n + 1 - d) ≤
        (((d - 1 : ℕ) : ℝ) / (k : ℝ)) *
          (expectedSubsetEntropy ρ (d - 1) - expectedSubsetEntropy ρ (n + 1 - d)) := by
      have hsum_fixed := Finset.sum_le_sum fun J (hJ : J ∈
          (Finset.univ : Finset (Fin n)).powersetCard (n + 1 - d)) =>
        hfixed J (Finset.mem_powersetCard.mp hJ).2
      have hc_nd_pos : (0 : ℝ) < Nat.choose n (n + 1 - d) :=
        Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      have hL : (Nat.choose n (n + 1 - d) : ℝ)⁻¹ *
          ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard (n + 1 - d),
            (Cslib.Quantum.vonNeumannEntropy ρ -
              Cslib.Quantum.vonNeumannEntropy (subsetMarginalPlain ρ J)) =
          Cslib.Quantum.vonNeumannEntropy ρ - expectedSubsetEntropy ρ (n + 1 - d) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hc_nd_pos.ne',
          expectedSubsetEntropy]
      -- Double count `(J, K)` with `#J = n + 1 - d`, `K ⊆ Jᶜ`, `#K = k` by `I' = K ∪ J`.
      have hdouble_U :
          ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard (n + 1 - d),
            ∑ K ∈ Jᶜ.powersetCard k,
              Cslib.Quantum.vonNeumannEntropy (subsetMarginalPlain ρ (K ∪ J)) =
          (Nat.choose (d - 1) k : ℝ) *
            ∑ I' ∈ (Finset.univ : Finset (Fin n)).powersetCard (d - 1),
              Cslib.Quantum.vonNeumannEntropy (subsetMarginalPlain ρ I') := by
        have hbij :
            ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard (n + 1 - d),
              ∑ K ∈ Jᶜ.powersetCard k,
                Cslib.Quantum.vonNeumannEntropy (subsetMarginalPlain ρ (K ∪ J)) =
            ∑ I' ∈ (Finset.univ : Finset (Fin n)).powersetCard (d - 1),
              ∑ _K ∈ I'.powersetCard k,
                Cslib.Quantum.vonNeumannEntropy (subsetMarginalPlain ρ I') := by
          rw [Finset.sum_sigma', Finset.sum_sigma']
          refine Finset.sum_bij (fun p _ => ⟨p.2 ∪ p.1, p.2⟩) ?_ ?_ ?_ ?_
          · rintro ⟨J, K⟩ hp
            simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and]
              at hp ⊢
            have hdisj : Disjoint K J := Finset.subset_compl_iff_disjoint_right.mp hp.2.1
            refine ⟨?_, Finset.subset_union_left, hp.2.2⟩
            rw [Finset.card_union_of_disjoint hdisj, hp.1, hp.2.2]; omega
          · rintro ⟨J₁, K₁⟩ hp₁ ⟨J₂, K₂⟩ hp₂ heq
            simp only [Sigma.mk.inj_iff] at heq
            obtain ⟨hU, rfl⟩ := heq
            simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hp₁ hp₂
            have hd1 : Disjoint K₁ J₁ := Finset.subset_compl_iff_disjoint_right.mp hp₁.2.1
            have hd2 : Disjoint K₁ J₂ := Finset.subset_compl_iff_disjoint_right.mp hp₂.2.1
            have hJ : J₁ = J₂ := by
              calc
                J₁ = (K₁ ∪ J₁) \ K₁ := (Finset.union_sdiff_cancel_left hd1).symm
                _ = (K₁ ∪ J₂) \ K₁ := by rw [hU]
                _ = J₂ := Finset.union_sdiff_cancel_left hd2
            subst hJ; rfl
          · rintro ⟨I', K⟩ hp
            simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and]
              at hp
            refine ⟨⟨I' \ K, K⟩, ?_, ?_⟩
            · simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and]
              refine ⟨by rw [Finset.card_sdiff_of_subset hp.2.1, hp.1, hp.2.2]; omega,
                Finset.subset_compl_iff_disjoint_right.mpr Finset.disjoint_sdiff, hp.2.2⟩
            · simp [Finset.union_sdiff_of_subset hp.2.1]
          · rintro ⟨J, K⟩ _; rfl
        rw [hbij, Finset.mul_sum]
        refine sum_congr rfl fun I' hI' => ?_
        rw [Finset.sum_const, Finset.card_powersetCard, (Finset.mem_powersetCard.mp hI').2,
          nsmul_eq_mul]
      have hdouble_J :
          ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard (n + 1 - d),
            ∑ _K ∈ Jᶜ.powersetCard k,
              Cslib.Quantum.vonNeumannEntropy (subsetMarginalPlain ρ J) =
          (Nat.choose (d - 1) k : ℝ) *
            ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard (n + 1 - d),
              Cslib.Quantum.vonNeumannEntropy (subsetMarginalPlain ρ J) := by
        rw [Finset.mul_sum]
        refine sum_congr rfl fun J hJ => ?_
        have hJc : #Jᶜ = d - 1 := by
          rw [Finset.card_compl, Fintype.card_fin, (Finset.mem_powersetCard.mp hJ).2]; omega
        rw [Finset.sum_const, Finset.card_powersetCard, hJc, nsmul_eq_mul]
      have hc_k_pos : (0 : ℝ) < Nat.choose (d - 1) k := Nat.cast_pos.mpr (Nat.choose_pos hk_le)
      have hsym : Nat.choose n (n + 1 - d) = Nat.choose n (d - 1) := by
        have h := Nat.choose_symm hd1_le_n
        rwa [show n - (d - 1) = n + 1 - d by omega] at h
      have hR : (Nat.choose n (n + 1 - d) : ℝ)⁻¹ *
          ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard (n + 1 - d),
            (((d - 1 : ℕ) : ℝ) / (k : ℝ)) *
              ((Nat.choose (d - 1) k : ℝ)⁻¹ *
                ∑ K ∈ Jᶜ.powersetCard k,
                  (Cslib.Quantum.vonNeumannEntropy (subsetMarginalPlain ρ (K ∪ J)) -
                    Cslib.Quantum.vonNeumannEntropy (subsetMarginalPlain ρ J))) =
          (((d - 1 : ℕ) : ℝ) / (k : ℝ)) *
            (expectedSubsetEntropy ρ (d - 1) - expectedSubsetEntropy ρ (n + 1 - d)) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        simp_rw [Finset.sum_sub_distrib]
        rw [hdouble_U, hdouble_J, ← mul_sub, inv_mul_cancel_left₀ hc_k_pos.ne']
        rw [expectedSubsetEntropy, expectedSubsetEntropy, ← hsym]
        ring
      have hmul := mul_le_mul_of_nonneg_left hsum_fixed (inv_nonneg.mpr hc_nd_pos.le)
      rwa [hL, hR] at hmul
    have hk_cast : (k : ℝ) = -((n : ℝ) - 2 * d + 2) := by
      have : k = 2 * d - 2 - n := by omega
      rw [this, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast; ring
    have ht_eq : (expectedSubsetEntropy ρ (d - 1) - expectedSubsetEntropy ρ (n + 1 - d)) /
        (k : ℝ) = t := by
      dsimp only [t]
      rw [hk_cast]
      field_simp [hneg.ne]
      ring
    have hprod : (((d - 1 : ℕ) : ℝ) / (k : ℝ)) *
        (expectedSubsetEntropy ρ (d - 1) - expectedSubsetEntropy ρ (n + 1 - d)) =
        ((d - 1 : ℕ) : ℝ) * t := by
      rw [← ht_eq]; ring
    linarith
  exact ⟨ht_nonneg, ht_le_sbar, hsbar_le_log, hmain⟩

end SubsetMarginals

end Papers.arxiv_2202_02184
