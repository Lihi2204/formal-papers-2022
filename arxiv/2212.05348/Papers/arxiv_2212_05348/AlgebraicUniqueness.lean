module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Veliz-Cuba, Vanessa Newsome-Slade,
   Elena S. Dimitrova, "A unified approach to reverse engineering and data selection for unique
   network identification", arXiv:2212.05348 (v1), https://arxiv.org/abs/2212.05348, DOI:
   https://doi.org/10.1137/22m1540570. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2212_05348.StanleyReisnerIdeals

import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Candidate Monomial Types, Conjugate Conflict, and Algebraic Uniqueness

Formalization of the signed and unsigned candidate monomial families $\mathcal{M}_\Omega(V)$ and
$\mathcal{M}(V)$, the Type 1 / Type 2 / Type 3a / Type 3b classification, conjugate-pair
inconsistency for signed pseudomonomial and extended ideals, the characteristic-$2$ counterexample,
and the algebraic sufficient conditions for unique signed and unsigned min-sets from Section 3.3 of
`arXiv:2212.05348v1` (`main.tex`, lines 495–578).

## Main declarations

- **Candidate monomial families and Types 1, 2, 3a, 3b**: `candidateExtSupports`,
  `candidateExtMonomials`, `extendedDiffSet_swap`, `map_swap_mem_candidateExtSupports`,
  `rename_swap_mem_candidateExtMonomials`, `candidateUnsignedSupports`,
  `candidateUnsignedMonomials`, `IsExtType1`, `IsExtType2`, `IsExtType3a`, `IsExtType3b`,
  `isExtType2_or_isExtType3a_or_isExtType3b`, `IsExtType1.isExtType3a`,
  `pairwise_disjoint_extTypes`, `IsUnsignedType1`, `IsUnsignedType2`, `IsUnsignedType3a`,
  `IsUnsignedType3b`, `isUnsignedType2_or_isUnsignedType3a_or_isUnsignedType3b`,
  `IsUnsignedType1.isUnsignedType3a`.
- **Conjugate conflict, characteristic-$2$ counterexample, and ternary benchmark**:
  `signedDataIdeal_eq_top_of_exists_conj_mem`, `signedMinSets_eq_empty_of_signedDataIdeal_eq_top`,
  `signedModelSpace_eq_empty_of_signedDataIdeal_eq_top`, `not_exists_unate_of_exists_conj_mem`,
  `not_exists_unate_of_exists_conj_mem_field`, `signedDataIdeal_eq_top_of_exists_ext_conj_mem`,
  `signedMinSets_eq_empty_of_exists_ext_conj_mem_field`,
  `charTwo_counterexample_signedDataIdeal_conj`, `example39Data`,
  `sub_one_mem_signedDataIdeal_example39Data`, `add_one_mem_signedDataIdeal_example39Data`,
  `signedDataIdeal_example39Data`, `signedDataIdeal_example39Data_eq_top`,
  `signedDataIdeal_example39Data_eq_top_field`, `signedMinSets_example39Data`,
  `signedModelSpace_example39Data`, `not_exists_unate_example39Data`.
- **Algebraic uniqueness theorems and Type 2 / Type 3a benchmarks**:
  `extendedDataIdeal_ioDataOf_ne_top`, `exists_extMinSets_eq_singleton_of_isPrime`,
  `subsingleton_signedMinSets_of_isPrime_extendedDataIdeal`,
  `subsingleton_signedMinSets_ioDataOf_of_isExtType1_or_isExtType3a`,
  `ncard_signedMinSets_ioDataOf_le_one_of_isExtType1_or_isExtType3a`,
  `existsUnique_isSignedMinSet_ioDataOf_of_isExtType1_or_isExtType3a`,
  `type2SingleSignedWitnessInputs`, `type2SingleSignedWitnessTarget`,
  `isExtType2_type2SingleSignedWitnessInputs`,
  `not_isPrime_extendedDataIdeal_type2SingleSignedWitness`,
  `signedMinSets_type2SingleSignedWitness`, `ncard_signedMinSets_type2SingleSignedWitness`,
  `example311Inputs`, `candidateExtSupports_example311Inputs`, `not_isExtType1_example311Inputs`,
  `not_isExtType2_example311Inputs`, `isExtType3a_example311Inputs`,
  `subsingleton_signedMinSets_example311Inputs`,
  `existsUnique_isUnsignedMinSet_ioDataOf_of_isUnsignedType1_or_isUnsignedType3a`,
  `ncard_unsignedMinSets_ioDataOf_eq_one_of_isUnsignedType1_or_isUnsignedType3a`.

## Source correspondence

- Candidate monomial families $\mathcal{M}_\Omega$, $\mathcal{M}$, sign-conjugate symmetry, and
  Types 1, 2, 3a, 3b (`main.tex:495–507`): `candidateExtSupports`, `candidateExtMonomials`,
  `extendedDiffSet_swap`, `map_swap_mem_candidateExtSupports`,
  `rename_swap_mem_candidateExtMonomials`, `candidateUnsignedSupports`,
  `candidateUnsignedMonomials`, `IsExtType1`, `IsExtType2`, `IsExtType3a`, `IsExtType3b`,
  `isExtType2_or_isExtType3a_or_isExtType3b`, `IsExtType1.isExtType3a`,
  `pairwise_disjoint_extTypes`, `IsUnsignedType1`, `IsUnsignedType2`, `IsUnsignedType3a`,
  `IsUnsignedType3b`, `isUnsignedType2_or_isUnsignedType3a_or_isUnsignedType3b`,
  `IsUnsignedType1.isUnsignedType3a`.
- Conjugate-variable obstruction to unate fitting (,
  `main.tex:510–517`) and extended-ideal form (`main.tex:547`):
  `signedDataIdeal_eq_top_of_exists_conj_mem`, `signedMinSets_eq_empty_of_signedDataIdeal_eq_top`,
  `signedModelSpace_eq_empty_of_signedDataIdeal_eq_top`, `not_exists_unate_of_exists_conj_mem`,
  `not_exists_unate_of_exists_conj_mem_field`, `signedDataIdeal_eq_top_of_exists_ext_conj_mem`,
  `signedMinSets_eq_empty_of_exists_ext_conj_mem_field`,
  `charTwo_counterexample_signedDataIdeal_conj`.
- Ternary dataset with no signed min-set (, `main.tex:519–537`):
  `example39Data`, `sub_one_mem_signedDataIdeal_example39Data`,
  `add_one_mem_signedDataIdeal_example39Data`, `signedDataIdeal_example39Data`,
  `signedDataIdeal_example39Data_eq_top`, `signedDataIdeal_example39Data_eq_top_field`,
  `signedMinSets_example39Data`, `signedModelSpace_example39Data`,
  `not_exists_unate_example39Data`.
- Sufficient condition for at most one signed min-set (,
  `main.tex:540–550`) and Type 2 single-signed-witness remark (`main.tex:552`):
  `extendedDataIdeal_ioDataOf_ne_top`, `exists_extMinSets_eq_singleton_of_isPrime`,
  `subsingleton_signedMinSets_of_isPrime_extendedDataIdeal`,
  `subsingleton_signedMinSets_ioDataOf_of_isExtType1_or_isExtType3a`,
  `ncard_signedMinSets_ioDataOf_le_one_of_isExtType1_or_isExtType3a`,
  `existsUnique_isSignedMinSet_ioDataOf_of_isExtType1_or_isExtType3a`,
  `type2SingleSignedWitnessInputs`, `type2SingleSignedWitnessTarget`,
  `isExtType2_type2SingleSignedWitnessInputs`,
  `not_isPrime_extendedDataIdeal_type2SingleSignedWitness`,
  `signedMinSets_type2SingleSignedWitness`, `ncard_signedMinSets_type2SingleSignedWitness`.
- Four-point ternary Type 3a input set (`main.tex:556–572`): `example311Inputs`,
  `candidateExtSupports_example311Inputs`, `not_isExtType1_example311Inputs`,
  `not_isExtType2_example311Inputs`, `isExtType3a_example311Inputs`,
  `subsingleton_signedMinSets_example311Inputs`.
- Unsigned uniqueness corollary (`main.tex:576–578`):
  `existsUnique_isUnsignedMinSet_ioDataOf_of_isUnsignedType1_or_isUnsignedType3a`,
  `ncard_unsignedMinSets_ioDataOf_eq_one_of_isUnsignedType1_or_isUnsignedType3a`.

## Formalization Notes

In  (`main.tex:510–517`, `arXiv:2212.05348v1`), the statement is
given over an arbitrary field $\mathbb{F}$ while the proof computes $(x_k + 1) - (x_k - 1)$ in
$\mathbb{F}_3$; in characteristic $2$, $x_k - 1 = x_k + 1$, so a unate dataset can satisfy
$x_k - 1 \in I^{\mathrm{sgn}}$ and $x_k + 1 \in I^{\mathrm{sgn}}$ simultaneously
(`charTwo_counterexample_signedDataIdeal_conj`). Formalized with explicit `IsUnit (2 : R)` /
`(2 : K) ≠ 0`. (Minor clerical slips: in `main.tex:552`, `y` / `\overline{x_2}` refers to $x_2$
(`Sum.inl 1`), and at the end of `main.tex:557`, `p(s_3, s_2) = x_3 + 1` refers to `p(s_4, s_3)`.)
-/

@[expose] public section

namespace Papers.arxiv_2212_05348

open MvPolynomial

section CandidateMonomialTypes

/-- Signed difference supports $\mathrm{supp}(m^{\mathrm{ext}}(s_1, s_2))$ over distinct pairs
$s_1 \neq s_2$ in $V$. -/
def candidateExtSupports {ι α : Type*} [Finite ι] [Preorder α] (V : Set (ι → α)) :
    Set (Finset (ι ⊕ ι)) :=
  {σ | ∃ s₁ ∈ V, ∃ s₂ ∈ V, s₁ ≠ s₂ ∧ σ = (extendedDiffSet s₁ s₂).toFinite.toFinset}
lemma candidateExtSupports_def {ι α : Type*} [Finite ι] [Preorder α] (V : Set (ι → α)) :
    candidateExtSupports V =
      {σ | ∃ s₁ ∈ V, ∃ s₂ ∈ V, s₁ ≠ s₂ ∧ σ = (extendedDiffSet s₁ s₂).toFinite.toFinset} := rfl
@[simp, grind =] lemma mem_candidateExtSupports_iff {ι α : Type*} [Finite ι] [Preorder α]
    {V : Set (ι → α)} {σ : Finset (ι ⊕ ι)} : σ ∈ candidateExtSupports V ↔
      ∃ s₁ ∈ V, ∃ s₂ ∈ V, s₁ ≠ s₂ ∧ σ = (extendedDiffSet s₁ s₂).toFinite.toFinset := Iff.rfl

/-- Candidate extended squarefree monomials $\mathcal{M}_\Omega(V)$ in $R[\iota \oplus \iota]$
generated by distinct input pairs in $V$. -/
noncomputable def candidateExtMonomials (R : Type*) [CommSemiring R] {ι α : Type*} [Finite ι]
    [Preorder α] (V : Set (ι → α)) : Set (MvPolynomial (ι ⊕ ι) R) :=
  squarefreeMonomial R '' candidateExtSupports V
lemma candidateExtMonomials_def (R : Type*) [CommSemiring R] {ι α : Type*} [Finite ι] [Preorder α]
    (V : Set (ι → α)) :
    candidateExtMonomials R V = squarefreeMonomial R '' candidateExtSupports V := rfl
@[simp, grind =] lemma mem_candidateExtMonomials_iff {R : Type*} [CommSemiring R] {ι α : Type*}
    [Finite ι] [Preorder α] {V : Set (ι → α)} {m : MvPolynomial (ι ⊕ ι) R} :
    m ∈ candidateExtMonomials R V ↔ ∃ σ ∈ candidateExtSupports V, squarefreeMonomial R σ = m :=
  Iff.rfl

/-- `candidateExtMonomials R V` consists of `extendedMonomial R s₁ s₂` for distinct
$s_1, s_2 \in V$. -/
theorem candidateExtMonomials_eq_setOf_extendedMonomial (R : Type*) [CommSemiring R] {ι α : Type*}
    [Finite ι] [Preorder α] (V : Set (ι → α)) :
    candidateExtMonomials R V =
      {m | ∃ s₁ ∈ V, ∃ s₂ ∈ V, s₁ ≠ s₂ ∧ m = extendedMonomial R s₁ s₂} := by
  ext m; simp only [mem_candidateExtMonomials_iff, mem_candidateExtSupports_iff, Set.mem_ofPred_eq,
    extendedMonomial_def]
  exact ⟨fun ⟨_, ⟨s₁, hs₁, s₂, hs₂, hne, rfl⟩, hm⟩ ↦ ⟨s₁, hs₁, s₂, hs₂, hne, hm.symm⟩,
    fun ⟨s₁, hs₁, s₂, hs₂, hne, hm⟩ ↦ ⟨_, ⟨s₁, hs₁, s₂, hs₂, hne, rfl⟩, hm.symm⟩⟩

/-- Reversing the input order $(s_1, s_2) \mapsto (s_2, s_1)$ maps `extendedDiffSet s₁ s₂` to its
sign-conjugate `Sum.swap '' extendedDiffSet s₁ s₂`. -/
theorem extendedDiffSet_swap {ι α : Type*} [Preorder α] (s₁ s₂ : ι → α) :
    extendedDiffSet s₂ s₁ = Sum.swap '' extendedDiffSet s₁ s₂ := by
  ext w; cases w <;> simp [Sum.exists]

/-- `candidateExtSupports V` is closed under sign conjugation via `Sum.swap`. -/
theorem map_swap_mem_candidateExtSupports {ι α : Type*} [Finite ι] [Preorder α]
    {V : Set (ι → α)} {σ : Finset (ι ⊕ ι)} (hσ : σ ∈ candidateExtSupports V) :
    σ.map (Equiv.sumComm ι ι).toEmbedding ∈ candidateExtSupports V := by
  obtain ⟨s₁, hs₁, s₂, hs₂, hne, rfl⟩ := hσ
  refine ⟨s₂, hs₂, s₁, hs₁, hne.symm, ?_⟩
  ext (k | k) <;> simp

/-- `candidateExtMonomials R V` is closed under variable-sign conjugation `rename Sum.swap`. -/
theorem rename_swap_mem_candidateExtMonomials {R ι α : Type*} [CommSemiring R] [Finite ι]
    [Preorder α] {V : Set (ι → α)} {m : MvPolynomial (ι ⊕ ι) R}
    (hm : m ∈ candidateExtMonomials R V) :
    rename Sum.swap m ∈ candidateExtMonomials R V := by
  obtain ⟨σ, hσ, rfl⟩ := hm
  refine ⟨_, map_swap_mem_candidateExtSupports hσ, ?_⟩
  simp [squarefreeMonomial_def, Finset.prod_map]

/-- Unsigned difference supports $\{k \mid s_1(k) \neq s_2(k)\}$ over distinct pairs
$s_1 \neq s_2$ in $V$. -/
def candidateUnsignedSupports {ι α : Type*} [Finite ι] (V : Set (ι → α)) : Set (Finset ι) :=
  {σ | ∃ s₁ ∈ V, ∃ s₂ ∈ V, s₁ ≠ s₂ ∧ σ = {k | s₁ k ≠ s₂ k}.toFinite.toFinset}
lemma candidateUnsignedSupports_def {ι α : Type*} [Finite ι] (V : Set (ι → α)) :
    candidateUnsignedSupports V =
      {σ | ∃ s₁ ∈ V, ∃ s₂ ∈ V, s₁ ≠ s₂ ∧ σ = {k | s₁ k ≠ s₂ k}.toFinite.toFinset} := rfl
@[simp, grind =] lemma mem_candidateUnsignedSupports_iff {ι α : Type*} [Finite ι]
    {V : Set (ι → α)} {σ : Finset ι} : σ ∈ candidateUnsignedSupports V ↔
      ∃ s₁ ∈ V, ∃ s₂ ∈ V, s₁ ≠ s₂ ∧ σ = {k | s₁ k ≠ s₂ k}.toFinite.toFinset := Iff.rfl

/-- Candidate unsigned squarefree monomials $\mathcal{M}(V)$ in $R[\iota]$ generated by distinct
input pairs in $V$. -/
noncomputable def candidateUnsignedMonomials (R : Type*) [CommSemiring R] {ι α : Type*} [Finite ι]
    (V : Set (ι → α)) : Set (MvPolynomial ι R) :=
  squarefreeMonomial R '' candidateUnsignedSupports V
lemma candidateUnsignedMonomials_def (R : Type*) [CommSemiring R] {ι α : Type*} [Finite ι]
    (V : Set (ι → α)) :
    candidateUnsignedMonomials R V = squarefreeMonomial R '' candidateUnsignedSupports V := rfl
@[simp, grind =] lemma mem_candidateUnsignedMonomials_iff {R : Type*} [CommSemiring R]
    {ι α : Type*} [Finite ι] {V : Set (ι → α)} {m : MvPolynomial ι R} :
    m ∈ candidateUnsignedMonomials R V ↔
      ∃ σ ∈ candidateUnsignedSupports V, squarefreeMonomial R σ = m := Iff.rfl

/-- `candidateUnsignedMonomials R V` consists of `unsignedMonomial R s₁ s₂` for distinct
$s_1, s_2 \in V$. -/
theorem candidateUnsignedMonomials_eq_setOf_unsignedMonomial (R : Type*) [CommSemiring R]
    {ι α : Type*} [Finite ι] (V : Set (ι → α)) :
    candidateUnsignedMonomials R V =
      {m | ∃ s₁ ∈ V, ∃ s₂ ∈ V, s₁ ≠ s₂ ∧ m = unsignedMonomial R s₁ s₂} := by
  ext m; simp only [mem_candidateUnsignedMonomials_iff, mem_candidateUnsignedSupports_iff,
    Set.mem_ofPred_eq, unsignedMonomial_def]
  exact ⟨fun ⟨_, ⟨s₁, hs₁, s₂, hs₂, hne, rfl⟩, hm⟩ ↦ ⟨s₁, hs₁, s₂, hs₂, hne, hm.symm⟩,
    fun ⟨s₁, hs₁, s₂, hs₂, hne, hm⟩ ↦ ⟨_, ⟨s₁, hs₁, s₂, hs₂, hne, rfl⟩, hm.symm⟩⟩

/-- Extended Type 1 condition on $V$: every candidate extended monomial in $\mathcal{M}_\Omega(V)$
is univariate. -/
def IsExtType1 {ι α : Type*} [Finite ι] [Preorder α] (V : Set (ι → α)) : Prop :=
  ∀ σ ∈ candidateExtSupports V, σ.card = 1
lemma isExtType1_def {ι α : Type*} [Finite ι] [Preorder α] (V : Set (ι → α)) :
    IsExtType1 V ↔ ∀ σ ∈ candidateExtSupports V, σ.card = 1 := Iff.rfl
@[simp, grind =] lemma isExtType1_iff {ι α : Type*} [Finite ι] [Preorder α] {V : Set (ι → α)} :
    IsExtType1 V ↔ ∀ σ ∈ candidateExtSupports V, σ.card = 1 := Iff.rfl

/-- Extended Type 2 condition on $V$: there exists a multivariate candidate support in
$\mathcal{M}_\Omega(V)$ containing no singleton candidate support from $\mathcal{M}_\Omega(V)$. -/
def IsExtType2 {ι α : Type*} [Finite ι] [Preorder α] (V : Set (ι → α)) : Prop :=
  ∃ σ ∈ candidateExtSupports V, 2 ≤ σ.card ∧
    ∀ w ∈ σ, ({w} : Finset (ι ⊕ ι)) ∉ candidateExtSupports V
lemma isExtType2_def {ι α : Type*} [Finite ι] [Preorder α] (V : Set (ι → α)) :
    IsExtType2 V ↔ ∃ σ ∈ candidateExtSupports V, 2 ≤ σ.card ∧
      ∀ w ∈ σ, ({w} : Finset (ι ⊕ ι)) ∉ candidateExtSupports V := Iff.rfl
@[simp, grind =] lemma isExtType2_iff {ι α : Type*} [Finite ι] [Preorder α] {V : Set (ι → α)} :
    IsExtType2 V ↔ ∃ σ ∈ candidateExtSupports V, 2 ≤ σ.card ∧
      ∀ w ∈ σ, ({w} : Finset (ι ⊕ ι)) ∉ candidateExtSupports V := Iff.rfl

/-- Extended Type 3a condition on $V$ over $R$: every multivariate candidate support in
$\mathcal{M}_\Omega(V)$ contains a singleton candidate support, and `extendedDataIdeal R` is prime
for every output assignment $T : (\iota \to \alpha) \to \alpha$. -/
def IsExtType3a (R : Type*) [CommSemiring R] {ι α : Type*} [Finite ι] [Preorder α]
    (V : Set (ι → α)) : Prop :=
  (∀ σ ∈ candidateExtSupports V, 2 ≤ σ.card →
    ∃ w ∈ σ, ({w} : Finset (ι ⊕ ι)) ∈ candidateExtSupports V) ∧
    ∀ T : (ι → α) → α, (extendedDataIdeal R (ioDataOf V T)).IsPrime
lemma isExtType3a_def (R : Type*) [CommSemiring R] {ι α : Type*} [Finite ι] [Preorder α]
    (V : Set (ι → α)) :
    IsExtType3a R V ↔ (∀ σ ∈ candidateExtSupports V, 2 ≤ σ.card →
      ∃ w ∈ σ, ({w} : Finset (ι ⊕ ι)) ∈ candidateExtSupports V) ∧
      ∀ T : (ι → α) → α, (extendedDataIdeal R (ioDataOf V T)).IsPrime := Iff.rfl
@[simp, grind =] lemma isExtType3a_iff {R : Type*} [CommSemiring R] {ι α : Type*} [Finite ι]
    [Preorder α] {V : Set (ι → α)} :
    IsExtType3a R V ↔ (∀ σ ∈ candidateExtSupports V, 2 ≤ σ.card →
      ∃ w ∈ σ, ({w} : Finset (ι ⊕ ι)) ∈ candidateExtSupports V) ∧
      ∀ T : (ι → α) → α, (extendedDataIdeal R (ioDataOf V T)).IsPrime := Iff.rfl

/-- Extended Type 3b condition on $V$ over $R$: every multivariate candidate support in
$\mathcal{M}_\Omega(V)$ contains a singleton candidate support, and there exists an output
assignment $T : (\iota \to \alpha) \to \alpha$ for which `extendedDataIdeal R` is not prime. -/
def IsExtType3b (R : Type*) [CommSemiring R] {ι α : Type*} [Finite ι] [Preorder α]
    (V : Set (ι → α)) : Prop :=
  (∀ σ ∈ candidateExtSupports V, 2 ≤ σ.card →
    ∃ w ∈ σ, ({w} : Finset (ι ⊕ ι)) ∈ candidateExtSupports V) ∧
    ∃ T : (ι → α) → α, ¬ (extendedDataIdeal R (ioDataOf V T)).IsPrime
lemma isExtType3b_def (R : Type*) [CommSemiring R] {ι α : Type*} [Finite ι] [Preorder α]
    (V : Set (ι → α)) :
    IsExtType3b R V ↔ (∀ σ ∈ candidateExtSupports V, 2 ≤ σ.card →
      ∃ w ∈ σ, ({w} : Finset (ι ⊕ ι)) ∈ candidateExtSupports V) ∧
      ∃ T : (ι → α) → α, ¬ (extendedDataIdeal R (ioDataOf V T)).IsPrime := Iff.rfl
@[simp, grind =] lemma isExtType3b_iff {R : Type*} [CommSemiring R] {ι α : Type*} [Finite ι]
    [Preorder α] {V : Set (ι → α)} :
    IsExtType3b R V ↔ (∀ σ ∈ candidateExtSupports V, 2 ≤ σ.card →
      ∃ w ∈ σ, ({w} : Finset (ι ⊕ ι)) ∈ candidateExtSupports V) ∧
      ∃ T : (ι → α) → α, ¬ (extendedDataIdeal R (ioDataOf V T)).IsPrime := Iff.rfl

/-- Every input set $V$ satisfies at least one of `IsExtType2 V`, `IsExtType3a R V`, or
`IsExtType3b R V`. -/
theorem isExtType2_or_isExtType3a_or_isExtType3b (R : Type*) [CommSemiring R] {ι α : Type*}
    [Finite ι] [Preorder α] (V : Set (ι → α)) :
    IsExtType2 V ∨ IsExtType3a R V ∨ IsExtType3b R V := by
  by_cases h2 : IsExtType2 V
  · exact .inl h2
  · have h3 : ∀ σ ∈ candidateExtSupports V, 2 ≤ σ.card →
        ∃ w ∈ σ, ({w} : Finset (ι ⊕ ι)) ∈ candidateExtSupports V := by
      rw [isExtType2_iff] at h2; push Not at h2; exact h2
    by_cases hall : ∀ T : (ι → α) → α, (extendedDataIdeal R (ioDataOf V T)).IsPrime
    · exact .inr (.inl ⟨h3, hall⟩)
    · push Not at hall; exact .inr (.inr ⟨h3, hall⟩)

private lemma isPrime_extendedDataIdeal_ioDataOf_of_isExtType1 (R : Type*) [CommRing R]
    [IsDomain R] {ι α β : Type*} [Finite ι] [Preorder α] [Preorder β] {V : Set (ι → α)}
    (h1 : IsExtType1 V) (T : (ι → α) → β) :
    (extendedDataIdeal R (ioDataOf V T)).IsPrime := by
  let S : Set (ι ⊕ ι) := {w | ∃ s₁ ∈ V, ∃ s₂ ∈ V, T s₁ < T s₂ ∧
    (extendedDiffSet s₁ s₂).toFinite.toFinset = {w}}
  suffices hIS : extendedDataIdeal R (ioDataOf V T) = coordVarIdeal R S from
    (exists_eq_coordVarIdeal_iff_isPrime (isSquarefreeMonomialIdeal_extendedDataIdeal R _)).mp
      ⟨S, hIS⟩
  refine le_antisymm ?_ ?_
  · rw [extendedDataIdeal_def, Ideal.span_le]
    rintro _ ⟨p, hp, q, hq, hlt, rfl⟩
    obtain ⟨hs₁, ht₁⟩ := mem_ioDataOf_iff.mp hp
    obtain ⟨hs₂, ht₂⟩ := mem_ioDataOf_iff.mp hq
    have hlt' : T p.1 < T q.1 := ht₁.symm ▸ ht₂.symm ▸ hlt
    have hne : p.1 ≠ q.1 := fun heq ↦ lt_irrefl (T p.1) (heq ▸ hlt')
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (h1 _ ⟨p.1, hs₁, q.1, hs₂, hne, rfl⟩)
    rw [extendedMonomial_def, hw, squarefreeMonomial_singleton, coordVarIdeal_def]
    exact Ideal.subset_span ⟨w, ⟨p.1, hs₁, q.1, hs₂, hlt', hw⟩, rfl⟩
  · rw [coordVarIdeal_def, Ideal.span_le]
    rintro _ ⟨w, ⟨s₁, hs₁, s₂, hs₂, hlt, hw⟩, rfl⟩
    rw [extendedDataIdeal_def, ← squarefreeMonomial_singleton R w, ← hw, ← extendedMonomial_def]
    exact Ideal.subset_span
      ⟨(s₁, T s₁), mem_ioDataOf_iff.mpr ⟨hs₁, rfl⟩, (s₂, T s₂), mem_ioDataOf_iff.mpr ⟨hs₂, rfl⟩,
        hlt, rfl⟩

/-- Over an integral domain $R$, every extended Type 1 input set also satisfies the extended
Type 3a condition. -/
theorem IsExtType1.isExtType3a (R : Type*) [CommRing R] [IsDomain R] {ι α : Type*} [Finite ι]
    [Preorder α] {V : Set (ι → α)} (h1 : IsExtType1 V) : IsExtType3a R V :=
  ⟨fun σ hσ hcard ↦ absurd (h1 σ hσ) (by omega),
    isPrime_extendedDataIdeal_ioDataOf_of_isExtType1 R h1⟩

/-- `IsExtType2 V`, `IsExtType3a R V`, and `IsExtType3b R V` are mutually exclusive; when $V$ has
at least one multivariate candidate support, `IsExtType1 V` is also false so all four extended
types are pairwise disjoint. -/
theorem pairwise_disjoint_extTypes (R : Type*) [CommSemiring R] {ι α : Type*} [Finite ι]
    [Preorder α] (V : Set (ι → α)) :
    ¬ (IsExtType2 V ∧ IsExtType3a R V) ∧
    ¬ (IsExtType2 V ∧ IsExtType3b R V) ∧
    ¬ (IsExtType3a R V ∧ IsExtType3b R V) ∧
    ((∃ σ ∈ candidateExtSupports V, 2 ≤ σ.card) → ¬ IsExtType1 V) :=
  ⟨fun ⟨⟨σ, hσ, hc, hno⟩, h3, _⟩ ↦ let ⟨w, hw, hm⟩ := h3 σ hσ hc; hno w hw hm,
    fun ⟨⟨σ, hσ, hc, hno⟩, h3, _⟩ ↦ let ⟨w, hw, hm⟩ := h3 σ hσ hc; hno w hw hm,
    fun ⟨⟨_, hall⟩, _, T, hnot⟩ ↦ hnot (hall T),
    fun ⟨σ, hσ, hc⟩ h1 ↦ by have := h1 σ hσ; omega⟩

/-- Unsigned Type 1 condition on $V$: every candidate unsigned monomial in $\mathcal{M}(V)$ is
univariate. -/
def IsUnsignedType1 {ι α : Type*} [Finite ι] (V : Set (ι → α)) : Prop :=
  ∀ σ ∈ candidateUnsignedSupports V, σ.card = 1
lemma isUnsignedType1_def {ι α : Type*} [Finite ι] (V : Set (ι → α)) :
    IsUnsignedType1 V ↔ ∀ σ ∈ candidateUnsignedSupports V, σ.card = 1 := Iff.rfl
@[simp, grind =] lemma isUnsignedType1_iff {ι α : Type*} [Finite ι] {V : Set (ι → α)} :
    IsUnsignedType1 V ↔ ∀ σ ∈ candidateUnsignedSupports V, σ.card = 1 := Iff.rfl

/-- Unsigned Type 2 condition on $V$: there exists a multivariate candidate support in
$\mathcal{M}(V)$ none of whose coordinates belongs to $\mathcal{M}(V)$ as a singleton. -/
def IsUnsignedType2 {ι α : Type*} [Finite ι] (V : Set (ι → α)) : Prop :=
  ∃ σ ∈ candidateUnsignedSupports V, 2 ≤ σ.card ∧
    ∀ k ∈ σ, ({k} : Finset ι) ∉ candidateUnsignedSupports V
lemma isUnsignedType2_def {ι α : Type*} [Finite ι] (V : Set (ι → α)) :
    IsUnsignedType2 V ↔ ∃ σ ∈ candidateUnsignedSupports V, 2 ≤ σ.card ∧
      ∀ k ∈ σ, ({k} : Finset ι) ∉ candidateUnsignedSupports V := Iff.rfl
@[simp, grind =] lemma isUnsignedType2_iff {ι α : Type*} [Finite ι] {V : Set (ι → α)} :
    IsUnsignedType2 V ↔ ∃ σ ∈ candidateUnsignedSupports V, 2 ≤ σ.card ∧
      ∀ k ∈ σ, ({k} : Finset ι) ∉ candidateUnsignedSupports V := Iff.rfl

/-- Unsigned Type 3a condition on $V$ over $R$ and output alphabet $\beta$: every multivariate
candidate support in $\mathcal{M}(V)$ contains a singleton candidate support, and
`unsignedDataIdeal R` is prime for every output assignment $T : (\iota \to \alpha) \to \beta$. -/
def IsUnsignedType3a (R β : Type*) [CommSemiring R] {ι α : Type*} [Finite ι]
    (V : Set (ι → α)) : Prop :=
  (∀ σ ∈ candidateUnsignedSupports V, 2 ≤ σ.card →
    ∃ k ∈ σ, ({k} : Finset ι) ∈ candidateUnsignedSupports V) ∧
    ∀ T : (ι → α) → β, (unsignedDataIdeal R (ioDataOf V T)).IsPrime
lemma isUnsignedType3a_def (R β : Type*) [CommSemiring R] {ι α : Type*} [Finite ι]
    (V : Set (ι → α)) :
    IsUnsignedType3a R β V ↔ (∀ σ ∈ candidateUnsignedSupports V, 2 ≤ σ.card →
      ∃ k ∈ σ, ({k} : Finset ι) ∈ candidateUnsignedSupports V) ∧
      ∀ T : (ι → α) → β, (unsignedDataIdeal R (ioDataOf V T)).IsPrime := Iff.rfl
@[simp, grind =] lemma isUnsignedType3a_iff {R β : Type*} [CommSemiring R] {ι α : Type*}
    [Finite ι] {V : Set (ι → α)} :
    IsUnsignedType3a R β V ↔ (∀ σ ∈ candidateUnsignedSupports V, 2 ≤ σ.card →
      ∃ k ∈ σ, ({k} : Finset ι) ∈ candidateUnsignedSupports V) ∧
      ∀ T : (ι → α) → β, (unsignedDataIdeal R (ioDataOf V T)).IsPrime := Iff.rfl

/-- Unsigned Type 3b condition on $V$ over $R$ and output alphabet $\beta$: every multivariate
candidate support in $\mathcal{M}(V)$ contains a singleton candidate support, and some output
assignment $T : (\iota \to \alpha) \to \beta$ makes `unsignedDataIdeal R` non-prime. -/
def IsUnsignedType3b (R β : Type*) [CommSemiring R] {ι α : Type*} [Finite ι]
    (V : Set (ι → α)) : Prop :=
  (∀ σ ∈ candidateUnsignedSupports V, 2 ≤ σ.card →
    ∃ k ∈ σ, ({k} : Finset ι) ∈ candidateUnsignedSupports V) ∧
    ∃ T : (ι → α) → β, ¬ (unsignedDataIdeal R (ioDataOf V T)).IsPrime
lemma isUnsignedType3b_def (R β : Type*) [CommSemiring R] {ι α : Type*} [Finite ι]
    (V : Set (ι → α)) :
    IsUnsignedType3b R β V ↔ (∀ σ ∈ candidateUnsignedSupports V, 2 ≤ σ.card →
      ∃ k ∈ σ, ({k} : Finset ι) ∈ candidateUnsignedSupports V) ∧
      ∃ T : (ι → α) → β, ¬ (unsignedDataIdeal R (ioDataOf V T)).IsPrime := Iff.rfl
@[simp, grind =] lemma isUnsignedType3b_iff {R β : Type*} [CommSemiring R] {ι α : Type*}
    [Finite ι] {V : Set (ι → α)} :
    IsUnsignedType3b R β V ↔ (∀ σ ∈ candidateUnsignedSupports V, 2 ≤ σ.card →
      ∃ k ∈ σ, ({k} : Finset ι) ∈ candidateUnsignedSupports V) ∧
      ∃ T : (ι → α) → β, ¬ (unsignedDataIdeal R (ioDataOf V T)).IsPrime := Iff.rfl

/-- Every input set $V$ satisfies at least one of `IsUnsignedType2 V`, `IsUnsignedType3a R β V`,
or `IsUnsignedType3b R β V`. -/
theorem isUnsignedType2_or_isUnsignedType3a_or_isUnsignedType3b (R β : Type*) [CommSemiring R]
    {ι α : Type*} [Finite ι] (V : Set (ι → α)) :
    IsUnsignedType2 V ∨ IsUnsignedType3a R β V ∨ IsUnsignedType3b R β V := by
  by_cases h2 : IsUnsignedType2 V
  · exact .inl h2
  · have h3 : ∀ σ ∈ candidateUnsignedSupports V, 2 ≤ σ.card →
        ∃ k ∈ σ, ({k} : Finset ι) ∈ candidateUnsignedSupports V := by
      rw [isUnsignedType2_iff] at h2; push Not at h2; exact h2
    by_cases hall : ∀ T : (ι → α) → β, (unsignedDataIdeal R (ioDataOf V T)).IsPrime
    · exact .inr (.inl ⟨h3, hall⟩)
    · push Not at hall; exact .inr (.inr ⟨h3, hall⟩)

private lemma isPrime_unsignedDataIdeal_ioDataOf_of_isUnsignedType1 (R : Type*) [CommRing R]
    [IsDomain R] {ι α β : Type*} [Finite ι] {V : Set (ι → α)} (h1 : IsUnsignedType1 V)
    (T : (ι → α) → β) :
    (unsignedDataIdeal R (ioDataOf V T)).IsPrime := by
  let S : Set ι := {k | ∃ s₁ ∈ V, ∃ s₂ ∈ V, T s₁ ≠ T s₂ ∧
    {j | s₁ j ≠ s₂ j}.toFinite.toFinset = {k}}
  suffices hIS : unsignedDataIdeal R (ioDataOf V T) = coordVarIdeal R S from
    (exists_eq_coordVarIdeal_iff_isPrime (isSquarefreeMonomialIdeal_unsignedDataIdeal R _)).mp
      ⟨S, hIS⟩
  refine le_antisymm ?_ ?_
  · rw [unsignedDataIdeal_def, Ideal.span_le]
    rintro _ ⟨p, hp, q, hq, hne_out, rfl⟩
    obtain ⟨hs₁, ht₁⟩ := mem_ioDataOf_iff.mp hp
    obtain ⟨hs₂, ht₂⟩ := mem_ioDataOf_iff.mp hq
    have hne_T : T p.1 ≠ T q.1 := ht₁.symm ▸ ht₂.symm ▸ hne_out
    have hne : p.1 ≠ q.1 := fun heq ↦ hne_T (congrArg T heq)
    obtain ⟨k, hk⟩ := Finset.card_eq_one.mp (h1 _ ⟨p.1, hs₁, q.1, hs₂, hne, rfl⟩)
    rw [unsignedMonomial_def, hk, squarefreeMonomial_singleton, coordVarIdeal_def]
    exact Ideal.subset_span ⟨k, ⟨p.1, hs₁, q.1, hs₂, hne_T, hk⟩, rfl⟩
  · rw [coordVarIdeal_def, Ideal.span_le]
    rintro _ ⟨k, ⟨s₁, hs₁, s₂, hs₂, hne_out, hk⟩, rfl⟩
    rw [unsignedDataIdeal_def, ← squarefreeMonomial_singleton R k, ← hk, ← unsignedMonomial_def]
    exact Ideal.subset_span
      ⟨(s₁, T s₁), mem_ioDataOf_iff.mpr ⟨hs₁, rfl⟩, (s₂, T s₂), mem_ioDataOf_iff.mpr ⟨hs₂, rfl⟩,
        hne_out, rfl⟩

/-- Over an integral domain $R$, every unsigned Type 1 input set also satisfies the unsigned
Type 3a condition. -/
theorem IsUnsignedType1.isUnsignedType3a (R β : Type*) [CommRing R] [IsDomain R] {ι α : Type*}
    [Finite ι] {V : Set (ι → α)} (h1 : IsUnsignedType1 V) : IsUnsignedType3a R β V :=
  ⟨fun σ hσ hcard ↦ absurd (h1 σ hσ) (by omega),
    isPrime_unsignedDataIdeal_ioDataOf_of_isUnsignedType1 R h1⟩

end CandidateMonomialTypes

section ConjugateConflictAndExample39

private lemma toFinset_lt {n : ℕ} {α : Type*} [Preorder α] (s₁ s₂ : Fin n → α)
    (σ : Finset (Fin n)) (h : ∀ k : Fin n, s₁ k < s₂ k ↔ k ∈ σ) :
    {k : Fin n | s₁ k < s₂ k}.toFinite.toFinset = σ := by
  ext k; simp [h]

private lemma signedPseudomonomial_eq_of_finsets (R : Type*) [CommRing R] {n : ℕ} {α : Type*}
    [Preorder α] (s₁ s₂ : Fin n → α) (σ₁ σ₂ : Finset (Fin n))
    (h₁ : ∀ k : Fin n, s₁ k < s₂ k ↔ k ∈ σ₁) (h₂ : ∀ k : Fin n, s₂ k < s₁ k ↔ k ∈ σ₂) :
    signedPseudomonomial R s₁ s₂ =
      (∏ k ∈ σ₁, (X k - 1)) * (∏ k ∈ σ₂, (X k + 1)) := by
  rw [signedPseudomonomial_def, toFinset_lt s₁ s₂ σ₁ h₁, toFinset_lt s₂ s₁ σ₂ h₂]

/-- Over a commutative ring $R$ in which $2$ is a unit, if both $x_k - 1$ and $x_k + 1$ belong to
`signedDataIdeal R D` for some coordinate $k$, then `signedDataIdeal R D = ⊤`. -/
theorem signedDataIdeal_eq_top_of_exists_conj_mem {R ι α β : Type*} [CommRing R]
    (h2 : IsUnit (2 : R)) [Finite ι] [Preorder α] [Preorder β] {D : Set ((ι → α) × β)}
    (hconj : ∃ k : ι, (X k - 1 : MvPolynomial ι R) ∈ signedDataIdeal R D ∧
      (X k + 1 : MvPolynomial ι R) ∈ signedDataIdeal R D) :
    signedDataIdeal R D = ⊤ := by
  obtain ⟨k, hsub1, hadd1⟩ := hconj
  have hmem := (signedDataIdeal R D).sub_mem hadd1 hsub1
  exact Ideal.eq_top_of_isUnit_mem _
    ((show (X k + 1 : MvPolynomial ι R) - (X k - 1) = C 2 by rw [map_ofNat]; ring) ▸ hmem)
    (h2.map C)

/-- Over a nontrivial commutative ring $R$, if `signedDataIdeal R D = ⊤`, then
`signedModelSpace D = ∅`. -/
theorem signedModelSpace_eq_empty_of_signedDataIdeal_eq_top {R ι α β : Type*} [CommRing R]
    [Nontrivial R] [Finite ι] [LinearOrder α] [PartialOrder β] {D : Set ((ι → α) × β)}
    (htop : signedDataIdeal R D = ⊤) :
    signedModelSpace D = ∅ := by
  classical
  ext f; simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨hunate, hfit⟩
  let v : ι → R := fun i ↦ if i ∈ posVarSupport f then 1 else if i ∈ negVarSupport f then -1 else 0
  have hv_pos {k : ι} (hk : k ∈ posVarSupport f) : v k = 1 := by
    dsimp only [v]; split_ifs; rfl
  have hv_neg {k : ι} (hk : k ∈ negVarSupport f) : v k = -1 := by
    have hnpos : k ∉ posVarSupport f :=
      Set.disjoint_right.mp (disjoint_posVarSupport_negVarSupport f) hk
    dsimp only [v]; split_ifs; rfl
  have hker : signedDataIdeal R D ≤ RingHom.ker (aeval v).toRingHom := by
    rw [signedDataIdeal_def, Ideal.span_le]
    rintro _ ⟨p, hp, q, hq, hlt, rfl⟩
    have hnot : ¬ ((∀ i ∈ posVarSupport f, q.1 i ≤ p.1 i) ∧
        (∀ i ∈ negVarSupport f, p.1 i ≤ q.1 i)) := fun ⟨hpos, hneg⟩ ↦ by
      have hle := hunate.apply_le_of_posVarSupport_le_of_negVarSupport_ge hpos hneg
      rw [hfit q hq, hfit p hp] at hle
      exact not_lt_of_ge hle hlt
    change aeval v (signedPseudomonomial R p.1 q.1) = 0
    rw [signedPseudomonomial_def, map_mul, map_prod, map_prod]
    by_cases hpos_all : ∀ i ∈ posVarSupport f, q.1 i ≤ p.1 i
    · have ⟨k, hkneg, hqp⟩ : ∃ k ∈ negVarSupport f, q.1 k < p.1 k := by
        by_contra! hneg_all; exact hnot ⟨hpos_all, hneg_all⟩
      have h0 : (∏ x ∈ {k | q.1 k < p.1 k}.toFinite.toFinset,
          aeval v ((X x : MvPolynomial ι R) + 1)) = 0 :=
        Finset.prod_eq_zero ((Set.Finite.mem_toFinset _).mpr hqp) (by simp [hv_neg hkneg])
      rw [h0, mul_zero]
    · push Not at hpos_all
      obtain ⟨k, hkpos, hpq⟩ := hpos_all
      have h0 : (∏ x ∈ {k | p.1 k < q.1 k}.toFinite.toFinset,
          aeval v ((X x : MvPolynomial ι R) - 1)) = 0 :=
        Finset.prod_eq_zero ((Set.Finite.mem_toFinset _).mpr hpq) (by simp [hv_pos hkpos])
      rw [h0, zero_mul]
  have h1 : aeval v (1 : MvPolynomial ι R) = 0 :=
    hker (htop ▸ (Submodule.mem_top : (1 : MvPolynomial ι R) ∈ ⊤))
  rw [map_one] at h1
  exact one_ne_zero h1

/-- Over a nontrivial commutative ring $R$, if `signedDataIdeal R D = ⊤`, then
`signedMinSets D = ∅`. -/
theorem signedMinSets_eq_empty_of_signedDataIdeal_eq_top {R ι α β : Type*} [CommRing R]
    [Nontrivial R] [Finite ι] [LinearOrder α] [PartialOrder β] {D : Set ((ι → α) × β)}
    (htop : signedDataIdeal R D = ⊤) :
    signedMinSets D = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro W hW
  exact (Set.eq_empty_iff_forall_notMem.mp
    (signedModelSpace_eq_empty_of_signedDataIdeal_eq_top htop)) _ hW.prop.choose_spec.1

/-- Over a nontrivial commutative ring $R$ with $2 \in R^\times$, if both $x_k - 1$ and $x_k + 1$
belong to `signedDataIdeal R D` for some coordinate $k$, then $I^{\mathrm{sgn}} = \top$, no signed
min-set exists, the signed model space is empty, and $\mathcal{D}$ does not come from any unate
function. -/
theorem not_exists_unate_of_exists_conj_mem {R ι α : Type*} [CommRing R] [Nontrivial R]
    (h2 : IsUnit (2 : R)) [Finite ι] [LinearOrder α] {D : Set ((ι → α) × α)}
    (hconj : ∃ k : ι, (X k - 1 : MvPolynomial ι R) ∈ signedDataIdeal R D ∧
      (X k + 1 : MvPolynomial ι R) ∈ signedDataIdeal R D) :
    signedDataIdeal R D = ⊤ ∧
      signedMinSets D = ∅ ∧
      signedModelSpace D = ∅ ∧
      ¬ ∃ f : (ι → α) → α, IsUnate f ∧ ∀ p ∈ D, f p.1 = p.2 := by
  have htop := signedDataIdeal_eq_top_of_exists_conj_mem h2 hconj
  have hmod := signedModelSpace_eq_empty_of_signedDataIdeal_eq_top htop
  exact ⟨htop, signedMinSets_eq_empty_of_signedDataIdeal_eq_top htop, hmod,
    fun ⟨f, hf⟩ ↦ (Set.eq_empty_iff_forall_notMem.mp hmod) f hf⟩

/-- Field specialization of `not_exists_unate_of_exists_conj_mem` when $(2 : K) \neq 0$. -/
theorem not_exists_unate_of_exists_conj_mem_field {K ι α : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    [Finite ι] [LinearOrder α] {D : Set ((ι → α) × α)}
    (hconj : ∃ k : ι, (X k - 1 : MvPolynomial ι K) ∈ signedDataIdeal K D ∧
      (X k + 1 : MvPolynomial ι K) ∈ signedDataIdeal K D) :
    signedDataIdeal K D = ⊤ ∧
      signedMinSets D = ∅ ∧
      signedModelSpace D = ∅ ∧
      ¬ ∃ f : (ι → α) → α, IsUnate f ∧ ∀ p ∈ D, f p.1 = p.2 :=
  not_exists_unate_of_exists_conj_mem h2.isUnit hconj

/-- If both $x_k$ (`X (Sum.inl k)`) and $\overline{x_k}$ (`X (Sum.inr k)`) belong to
`extendedDataIdeal R D` and $2 \in R^\times$, then `signedDataIdeal R D = ⊤`. -/
theorem signedDataIdeal_eq_top_of_exists_ext_conj_mem {R ι α β : Type*} [CommRing R]
    (h2 : IsUnit (2 : R)) [Finite ι] [Preorder α] [Preorder β] {D : Set ((ι → α) × β)}
    (hconj : ∃ k : ι, (X (Sum.inl k) : MvPolynomial (ι ⊕ ι) R) ∈ extendedDataIdeal R D ∧
      (X (Sum.inr k) : MvPolynomial (ι ⊕ ι) R) ∈ extendedDataIdeal R D) :
    signedDataIdeal R D = ⊤ := by
  obtain ⟨k, hinl, hinr⟩ := hconj
  refine signedDataIdeal_eq_top_of_exists_conj_mem h2 ⟨k, ?_, ?_⟩ <;>
    rw [← map_signedEvalAlgHom_extendedDataIdeal R D]
  · simpa using Ideal.mem_map_of_mem (signedEvalAlgHom R) hinl
  · simpa using Ideal.mem_map_of_mem (signedEvalAlgHom R) hinr

/-- Over a field $K$ with $(2 : K) \neq 0$, if both $x_k$ and $\overline{x_k}$ belong to
`extendedDataIdeal K D`, then `signedDataIdeal K D = ⊤` and `signedMinSets D = ∅`. -/
theorem signedMinSets_eq_empty_of_exists_ext_conj_mem_field {K ι α : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) [Finite ι] [LinearOrder α] {D : Set ((ι → α) × α)}
    (hconj : ∃ k : ι, (X (Sum.inl k) : MvPolynomial (ι ⊕ ι) K) ∈ extendedDataIdeal K D ∧
      (X (Sum.inr k) : MvPolynomial (ι ⊕ ι) K) ∈ extendedDataIdeal K D) :
    signedDataIdeal K D = ⊤ ∧ signedMinSets D = ∅ := by
  have htop := signedDataIdeal_eq_top_of_exists_ext_conj_mem h2.isUnit hconj
  exact ⟨htop, signedMinSets_eq_empty_of_signedDataIdeal_eq_top htop⟩

/-- Characteristic-$2$ counterexample over `ZMod 2`: for the unate coordinate projection
$f(x) = x_0$ on `Fin 1 → Bool` and $D = \mathrm{ioDataOf}(\mathrm{univ}, f)$, both $X_0 - 1$ and
$X_0 + 1$ lie in `signedDataIdeal (ZMod 2) D` even though $f \in \mathrm{Mod}^{\mathrm{sgn}}(D)$. -/
theorem charTwo_counterexample_signedDataIdeal_conj :
    let f : (Fin 1 → Bool) → Bool := fun x ↦ x 0
    let D : Set ((Fin 1 → Bool) × Bool) := ioDataOf Set.univ f
    IsUnate f ∧
      f ∈ signedModelSpace D ∧
      (X 0 - 1 : MvPolynomial (Fin 1) (ZMod 2)) ∈ signedDataIdeal (ZMod 2) D ∧
      (X 0 + 1 : MvPolynomial (Fin 1) (ZMod 2)) ∈ signedDataIdeal (ZMod 2) D := by
  intro f D
  have hf : IsUnate f := fun i ↦ by fin_cases i; exact .inl fun _ _ _ hle ↦ hle
  have hsub : (X 0 - 1 : MvPolynomial (Fin 1) (ZMod 2)) ∈ signedDataIdeal (ZMod 2) D := by
    have hpseudo : signedPseudomonomial (ZMod 2) (![false]) (![true]) = X 0 - 1 := by
      rw [signedPseudomonomial_eq_of_finsets (ZMod 2) (![false]) (![true]) {0} ∅
        (by decide) (by decide)]; simp
    rw [signedDataIdeal_def, ← hpseudo]
    exact Ideal.subset_span ⟨(![false], false), mem_ioDataOf_iff.mpr ⟨Set.mem_univ _, rfl⟩,
      (![true], true), mem_ioDataOf_iff.mpr ⟨Set.mem_univ _, rfl⟩, by decide, by dsimp only⟩
  have h2zero : (2 : MvPolynomial (Fin 1) (ZMod 2)) = 0 := by
    rw [← map_ofNat C 2, show (2 : ZMod 2) = 0 by decide, map_zero]
  refine ⟨hf, hf.mem_signedModelSpace_ioDataOf Set.univ, hsub, ?_⟩
  have heq : (X 0 + 1 : MvPolynomial (Fin 1) (ZMod 2)) = X 0 - 1 := by
    calc (X 0 + 1 : MvPolynomial (Fin 1) (ZMod 2))
      _ = (X 0 - 1) + 2 := by ring
      _ = X 0 - 1 := by rw [h2zero, add_zero]
  rwa [heq]

/-- Four-point ternary dataset $\{((1,1,0), 0), ((1,2,0), 1), ((1,2,2), 1), ((1,0,0), 2)\}$ over
`Fin 3` admitting no signed min-set. -/
def example39Data : Set ((Fin 3 → Fin 3) × Fin 3) :=
  {(![1, 1, 0], 0), (![1, 2, 0], 1), (![1, 2, 2], 1), (![1, 0, 0], 2)}
lemma example39Data_def :
    example39Data =
      {(![1, 1, 0], 0), (![1, 2, 0], 1), (![1, 2, 2], 1), (![1, 0, 0], 2)} := rfl
@[simp, grind =] lemma mem_example39Data_iff {p : (Fin 3 → Fin 3) × Fin 3} :
    p ∈ example39Data ↔
      p = (![1, 1, 0], 0) ∨ p = (![1, 2, 0], 1) ∨ p = (![1, 2, 2], 1) ∨ p = (![1, 0, 0], 2) := by
  simp [example39Data_def]

/-- The linear factor $X_1 - 1$ belongs to `signedDataIdeal R example39Data`. -/
theorem sub_one_mem_signedDataIdeal_example39Data (R : Type*) [CommRing R] :
    (X 1 - 1 : MvPolynomial (Fin 3) R) ∈ signedDataIdeal R example39Data := by
  have hpseudo : signedPseudomonomial R (![1, 1, 0] : Fin 3 → Fin 3) ![1, 2, 0] = X 1 - 1 := by
    rw [signedPseudomonomial_eq_of_finsets R _ _ {1} ∅ (by decide) (by decide)]; simp
  rw [signedDataIdeal_def, ← hpseudo]
  exact Ideal.subset_span ⟨(![1, 1, 0], 0), by simp, (![1, 2, 0], 1), by simp, by decide, rfl⟩

/-- The conjugate linear factor $X_1 + 1$ belongs to `signedDataIdeal R example39Data`. -/
theorem add_one_mem_signedDataIdeal_example39Data (R : Type*) [CommRing R] :
    (X 1 + 1 : MvPolynomial (Fin 3) R) ∈ signedDataIdeal R example39Data := by
  have hpseudo : signedPseudomonomial R (![1, 1, 0] : Fin 3 → Fin 3) ![1, 0, 0] = X 1 + 1 := by
    rw [signedPseudomonomial_eq_of_finsets R _ _ ∅ {1} (by decide) (by decide)]; simp
  rw [signedDataIdeal_def, ← hpseudo]
  exact Ideal.subset_span ⟨(![1, 1, 0], 0), by simp, (![1, 0, 0], 2), by simp, by decide, rfl⟩

/-- Explicit pseudomonomial generator presentation of `signedDataIdeal R example39Data`. -/
theorem signedDataIdeal_example39Data (R : Type*) [CommRing R] :
    signedDataIdeal R example39Data =
      Ideal.span {X 1 - 1, (X 1 - 1) * (X 2 - 1), X 1 + 1, (X 1 + 1) * (X 2 + 1)} := by
  refine le_antisymm ?_ ?_
  · rw [signedDataIdeal_def, Ideal.span_le]
    rintro _ ⟨p, hp, q, hq, hlt, rfl⟩
    rw [mem_example39Data_iff] at hp hq
    rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;>
      try (exfalso; revert hlt; decide)
    · rw [signedPseudomonomial_eq_of_finsets R _ _ {1} ∅ (by decide) (by decide)]
      simpa using Ideal.subset_span (by simp)
    · rw [signedPseudomonomial_eq_of_finsets R _ _ {1, 2} ∅ (by decide) (by decide),
        Finset.prod_pair (by decide)]; simpa using Ideal.subset_span (by simp)
    · rw [signedPseudomonomial_eq_of_finsets R _ _ ∅ {1} (by decide) (by decide)]
      simpa using Ideal.subset_span (by simp)
    · rw [signedPseudomonomial_eq_of_finsets R _ _ ∅ {1} (by decide) (by decide)]
      simpa using Ideal.subset_span (by simp)
    · rw [signedPseudomonomial_eq_of_finsets R _ _ ∅ {1, 2} (by decide) (by decide),
        Finset.prod_pair (by decide)]; simpa using Ideal.subset_span (by simp)
  · rw [Ideal.span_le]
    rintro p (rfl | rfl | rfl | rfl)
    · exact sub_one_mem_signedDataIdeal_example39Data R
    · exact Ideal.mul_mem_right (X 2 - 1) _ (sub_one_mem_signedDataIdeal_example39Data R)
    · exact add_one_mem_signedDataIdeal_example39Data R
    · exact Ideal.mul_mem_right (X 2 + 1) _ (add_one_mem_signedDataIdeal_example39Data R)

/-- When $2 \in R^\times$, `signedDataIdeal R example39Data = ⊤`. -/
theorem signedDataIdeal_example39Data_eq_top (R : Type*) [CommRing R] (h2 : IsUnit (2 : R)) :
    signedDataIdeal R example39Data = ⊤ :=
  signedDataIdeal_eq_top_of_exists_conj_mem h2
    ⟨1, sub_one_mem_signedDataIdeal_example39Data R, add_one_mem_signedDataIdeal_example39Data R⟩

/-- Over any field $K$ with $(2 : K) \neq 0$, `signedDataIdeal K example39Data = ⊤`. -/
theorem signedDataIdeal_example39Data_eq_top_field (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) :
    signedDataIdeal K example39Data = ⊤ :=
  signedDataIdeal_example39Data_eq_top K h2.isUnit

private lemma isUnit_two_zmod3 : IsUnit (2 : ZMod 3) := ⟨⟨2, 2, by decide, by decide⟩, rfl⟩

/-- `example39Data` has no signed min-sets (`signedMinSets example39Data = ∅`). -/
theorem signedMinSets_example39Data : signedMinSets example39Data = ∅ :=
  (not_exists_unate_of_exists_conj_mem isUnit_two_zmod3
    ⟨1, sub_one_mem_signedDataIdeal_example39Data (ZMod 3),
      add_one_mem_signedDataIdeal_example39Data (ZMod 3)⟩).2.1

/-- `example39Data` has empty signed model space (`signedModelSpace example39Data = ∅`). -/
theorem signedModelSpace_example39Data : signedModelSpace example39Data = ∅ :=
  (not_exists_unate_of_exists_conj_mem isUnit_two_zmod3
    ⟨1, sub_one_mem_signedDataIdeal_example39Data (ZMod 3),
      add_one_mem_signedDataIdeal_example39Data (ZMod 3)⟩).2.2.1

/-- `example39Data` is not realized by any unate function `f : (Fin 3 → Fin 3) → Fin 3`. -/
theorem not_exists_unate_example39Data :
    ¬ ∃ f : (Fin 3 → Fin 3) → Fin 3, IsUnate f ∧ ∀ p ∈ example39Data, f p.1 = p.2 :=
  (not_exists_unate_of_exists_conj_mem isUnit_two_zmod3
    ⟨1, sub_one_mem_signedDataIdeal_example39Data (ZMod 3),
      add_one_mem_signedDataIdeal_example39Data (ZMod 3)⟩).2.2.2

end ConjugateConflictAndExample39

section AlgebraicUniquenessAndBenchmarks

private lemma toFinset_extDiff {n : ℕ} {α : Type*} [Preorder α] (s₁ s₂ : Fin n → α)
    (σ : Finset (Fin n ⊕ Fin n))
    (hl : ∀ k : Fin n, s₁ k < s₂ k ↔ Sum.inl k ∈ σ)
    (hr : ∀ k : Fin n, s₂ k < s₁ k ↔ Sum.inr k ∈ σ) :
    (extendedDiffSet s₁ s₂).toFinite.toFinset = σ := by
  ext (k | k) <;> simp [hl, hr]

/-- Over a nontrivial commutative semiring $R$ and linearly ordered input alphabet $\alpha$,
`extendedDataIdeal R (ioDataOf V T)` is always a proper ideal (`≠ ⊤`). -/
theorem extendedDataIdeal_ioDataOf_ne_top (R : Type*) [CommSemiring R] [Nontrivial R]
    {ι α β : Type*} [Finite ι] [LinearOrder α] [Preorder β] (V : Set (ι → α))
    (T : (ι → α) → β) :
    extendedDataIdeal R (ioDataOf V T) ≠ ⊤ := by
  intro htop
  have hker :
      extendedDataIdeal R (ioDataOf V T) ≤ RingHom.ker (aeval (0 : ι ⊕ ι → R)).toRingHom := by
    rw [extendedDataIdeal_def, Ideal.span_le]
    rintro _ ⟨p, hp, q, hq, hlt, rfl⟩
    obtain ⟨_, ht₁⟩ := mem_ioDataOf_iff.mp hp
    obtain ⟨_, ht₂⟩ := mem_ioDataOf_iff.mp hq
    have hlt' : T p.1 < T q.1 := ht₁.symm ▸ ht₂.symm ▸ hlt
    have hne : p.1 ≠ q.1 := fun heq ↦ lt_irrefl (T p.1) (heq ▸ hlt')
    have ⟨k, hkne⟩ : ∃ k, p.1 k ≠ q.1 k := by
      by_contra! hall; exact hne (funext hall)
    change aeval (0 : ι ⊕ ι → R) (extendedMonomial R p.1 q.1) = 0
    rw [extendedMonomial_def, aeval_squarefreeMonomial]
    rcases lt_or_gt_of_ne hkne with hklt | hkgt
    · exact Finset.prod_eq_zero
        ((Set.Finite.mem_toFinset _).mpr (inl_mem_extendedDiffSet_iff.mpr hklt)) rfl
    · exact Finset.prod_eq_zero
        ((Set.Finite.mem_toFinset _).mpr (inr_mem_extendedDiffSet_iff.mpr hkgt)) rfl
  have h1 : aeval (0 : ι ⊕ ι → R) (1 : MvPolynomial (ι ⊕ ι) R) = 0 :=
    hker (htop ▸ (Submodule.mem_top : (1 : MvPolynomial (ι ⊕ ι) R) ∈ ⊤))
  rw [map_one] at h1
  exact one_ne_zero h1

private lemma isMinimalPrimaryDecomposition_singleton_of_isPrime {A : Type*} [CommRing A]
    {P : Ideal A} (hP : P.IsPrime) :
    P.IsMinimalPrimaryDecomposition {P} := by
  refine Ideal.isMinimalPrimaryDecomposition_iff_ideal.mpr
    ⟨Finset.inf_singleton, fun Q hQ ↦ (Finset.mem_singleton.mp hQ) ▸ hP.isPrimary,
      fun _ h₁ _ h₂ hne ↦ absurd ((Finset.mem_singleton.mp (Finset.mem_coe.mp h₁)).trans
        (Finset.mem_singleton.mp (Finset.mem_coe.mp h₂)).symm) hne, fun Q hQ hle ↦ ?_⟩
  obtain rfl := Finset.mem_singleton.mp hQ
  rw [Finset.erase_singleton, Finset.inf_empty] at hle
  exact hP.ne_top (top_le_iff.mp hle)

/-- When `extendedDataIdeal R D` is prime over an integral domain $R$, `extMinSets D` is a
singleton `{W}` with `extendedDataIdeal R D = coordVarIdeal R W`. -/
theorem exists_extMinSets_eq_singleton_of_isPrime {R ι α β : Type*} [CommRing R] [IsDomain R]
    [Finite ι] [Preorder α] [Preorder β] {D : Set ((ι → α) × β)}
    (hprime : (extendedDataIdeal R D).IsPrime) :
    ∃ W : Set (ι ⊕ ι), extMinSets D = {W} ∧ extendedDataIdeal R D = coordVarIdeal R W := by
  classical
  obtain ⟨W, hIW⟩ := (exists_eq_coordVarIdeal_iff_isPrime
    (isSquarefreeMonomialIdeal_extendedDataIdeal R D)).mpr hprime
  have ht : (extendedDataIdeal R D).IsMinimalPrimaryDecomposition {coordVarIdeal R W} :=
    hIW ▸ isMinimalPrimaryDecomposition_singleton_of_isPrime (hIW ▸ hprime)
  have heq := eq_of_isMinimalPrimaryDecomposition_extendedDataIdeal ht
  refine ⟨W, ?_, hIW⟩
  ext W'
  have hmem : coordVarIdeal R W' ∈ ({coordVarIdeal R W} : Finset _) ↔
      coordVarIdeal R W' ∈ (extMinSets D).toFinite.toFinset.image (coordVarIdeal R) := by
    rw [← heq]
  simpa [(coordVarIdeal_injective R).eq_iff] using hmem.symm

/-- When `extendedDataIdeal R D` is prime over an integral domain $R$, `signedMinSets D` has at
most one element (empty if `extMinSets D = {W}` has a sign conflict, and `{W}` otherwise). -/
theorem subsingleton_signedMinSets_of_isPrime_extendedDataIdeal {R ι α : Type*} [CommRing R]
    [IsDomain R] [Finite ι] [LinearOrder α] [Finite α] [Nonempty α] {D : Set ((ι → α) × α)}
    (hprime : (extendedDataIdeal R D).IsPrime) :
    (signedMinSets D).Subsingleton := by
  obtain ⟨W, hW, _⟩ := exists_extMinSets_eq_singleton_of_isPrime hprime
  rw [signedMinSets_eq_sep_extMinSets D, hW]
  exact Set.subsingleton_singleton.anti (Set.sep_subset _ _)

/-- Over an integral domain $R$, if an input set $V$ is of extended Type 1 or extended Type 3a,
then `ioDataOf V T` has at most one signed min-set for every output assignment
$T : (\iota \to \alpha) \to \alpha$. -/
theorem subsingleton_signedMinSets_ioDataOf_of_isExtType1_or_isExtType3a {R ι α : Type*}
    [CommRing R] [IsDomain R] [Finite ι] [LinearOrder α] [Finite α] [Nonempty α]
    {V : Set (ι → α)} (hV : IsExtType1 V ∨ IsExtType3a R V) (T : (ι → α) → α) :
    (signedMinSets (ioDataOf V T)).Subsingleton := by
  have h3a : IsExtType3a R V := hV.elim (fun h1 ↦ h1.isExtType3a R) id
  exact subsingleton_signedMinSets_of_isPrime_extendedDataIdeal (h3a.2 T)

/-- Cardinality form of algebraic signed uniqueness: if $V$ is of extended Type 1 or extended
Type 3a over an integral domain $R$, then `(signedMinSets (ioDataOf V T)).ncard ≤ 1` for every
$T : (\iota \to \alpha) \to \alpha$. -/
theorem ncard_signedMinSets_ioDataOf_le_one_of_isExtType1_or_isExtType3a {R ι α : Type*}
    [CommRing R] [IsDomain R] [Finite ι] [LinearOrder α] [Finite α] [Nonempty α]
    {V : Set (ι → α)} (hV : IsExtType1 V ∨ IsExtType3a R V) (T : (ι → α) → α) :
    (signedMinSets (ioDataOf V T)).ncard ≤ 1 := by
  have hsub := subsingleton_signedMinSets_ioDataOf_of_isExtType1_or_isExtType3a hV T
  rcases hsub.eq_empty_or_singleton with h | ⟨W, h⟩ <;> simp [h]

/-- If $V$ is of extended Type 1 or extended Type 3a over an integral domain $R$ and
$T : (\iota \to \alpha) \to \alpha$ is unate, then `ioDataOf V T` has a unique signed min-set. -/
theorem existsUnique_isSignedMinSet_ioDataOf_of_isExtType1_or_isExtType3a {R ι α : Type*}
    [CommRing R] [IsDomain R] [Finite ι] [LinearOrder α] [Finite α] [Nonempty α]
    {V : Set (ι → α)} (hV : IsExtType1 V ∨ IsExtType3a R V) {T : (ι → α) → α}
    (hT : IsUnate T) :
    ∃! W, IsSignedMinSet (ioDataOf V T) W := by
  obtain ⟨W, hW⟩ := nonempty_signedMinSets_ioDataOf_of_isUnate V hT
  exact ⟨W, hW, fun W' hW' ↦
    (subsingleton_signedMinSets_ioDataOf_of_isExtType1_or_isExtType3a hV T) hW' hW⟩

/-- Four-point even-parity Boolean input set
$\{(0,0,0), (1,0,1), (1,1,0), (0,1,1)\} \subseteq \mathrm{Fin}(2)^3$ of extended Type 2. -/
def type2SingleSignedWitnessInputs : Set (Fin 3 → Fin 2) :=
  {![0, 0, 0], ![1, 0, 1], ![1, 1, 0], ![0, 1, 1]}
lemma type2SingleSignedWitnessInputs_def :
    type2SingleSignedWitnessInputs = {![0, 0, 0], ![1, 0, 1], ![1, 1, 0], ![0, 1, 1]} := rfl
@[simp, grind =] lemma mem_type2SingleSignedWitnessInputs_iff {x : Fin 3 → Fin 2} :
    x ∈ type2SingleSignedWitnessInputs ↔
      x = ![0, 0, 0] ∨ x = ![1, 0, 1] ∨ x = ![1, 1, 0] ∨ x = ![0, 1, 1] := by
  simp [type2SingleSignedWitnessInputs_def]

/-- Output assignment mapping $(0,0,0), (1,0,1) \mapsto 0$ and $(1,1,0), (0,1,1) \mapsto 1$. -/
def type2SingleSignedWitnessTarget (x : Fin 3 → Fin 2) : Fin 2 := x 1
@[simp, grind =] lemma type2SingleSignedWitnessTarget_apply (x : Fin 3 → Fin 2) :
    type2SingleSignedWitnessTarget x = x 1 := rfl

/-- `type2SingleSignedWitnessInputs` satisfies `IsExtType2`: every distinct pair differs in two
coordinates, so no singleton belongs to `candidateExtSupports type2SingleSignedWitnessInputs`. -/
theorem isExtType2_type2SingleSignedWitnessInputs :
    IsExtType2 type2SingleSignedWitnessInputs := by
  have hcard2 : ∀ σ ∈ candidateExtSupports type2SingleSignedWitnessInputs, σ.card = 2 := by
    rintro _ ⟨s₁, hs₁, s₂, hs₂, hne, rfl⟩
    rw [mem_type2SingleSignedWitnessInputs_iff] at hs₁ hs₂
    rcases hs₁ with rfl | rfl | rfl | rfl <;> rcases hs₂ with rfl | rfl | rfl | rfl
    · exact absurd rfl hne
    · rw [toFinset_extDiff _ _ {Sum.inl 0, Sum.inl 2} (by decide) (by decide)]; decide
    · rw [toFinset_extDiff _ _ {Sum.inl 0, Sum.inl 1} (by decide) (by decide)]; decide
    · rw [toFinset_extDiff _ _ {Sum.inl 1, Sum.inl 2} (by decide) (by decide)]; decide
    · rw [toFinset_extDiff _ _ {Sum.inr 0, Sum.inr 2} (by decide) (by decide)]; decide
    · exact absurd rfl hne
    · rw [toFinset_extDiff _ _ {Sum.inl 1, Sum.inr 2} (by decide) (by decide)]; decide
    · rw [toFinset_extDiff _ _ {Sum.inr 0, Sum.inl 1} (by decide) (by decide)]; decide
    · rw [toFinset_extDiff _ _ {Sum.inr 0, Sum.inr 1} (by decide) (by decide)]; decide
    · rw [toFinset_extDiff _ _ {Sum.inr 1, Sum.inl 2} (by decide) (by decide)]; decide
    · exact absurd rfl hne
    · rw [toFinset_extDiff _ _ {Sum.inr 0, Sum.inl 2} (by decide) (by decide)]; decide
    · rw [toFinset_extDiff _ _ {Sum.inr 1, Sum.inr 2} (by decide) (by decide)]; decide
    · rw [toFinset_extDiff _ _ {Sum.inl 0, Sum.inr 1} (by decide) (by decide)]; decide
    · rw [toFinset_extDiff _ _ {Sum.inl 0, Sum.inr 2} (by decide) (by decide)]; decide
    · exact absurd rfl hne
  have hmem : (extendedDiffSet (![0, 0, 0] : Fin 3 → Fin 2) ![1, 0, 1]).toFinite.toFinset ∈
      candidateExtSupports type2SingleSignedWitnessInputs :=
    ⟨![0, 0, 0], by simp, ![1, 0, 1], by simp, by decide, rfl⟩
  exact ⟨_, hmem, by rw [hcard2 _ hmem], fun w _ hsing ↦ by
    have := hcard2 {w} hsing; simp at this⟩

private lemma type2SingleSignedWitness_hitting_iff {Y : Set (Fin 3 ⊕ Fin 3)} :
    (∀ p ∈ ioDataOf type2SingleSignedWitnessInputs type2SingleSignedWitnessTarget,
      ∀ q ∈ ioDataOf type2SingleSignedWitnessInputs type2SingleSignedWitnessTarget,
        p.2 < q.2 → ∃ w ∈ Y, w ∈ extendedDiffSet p.1 q.1) ↔
      Sum.inl 1 ∈ Y ∨
        (Sum.inl 0 ∈ Y ∧ Sum.inr 0 ∈ Y ∧ Sum.inl 2 ∈ Y ∧ Sum.inr 2 ∈ Y) := by
  refine ⟨fun h ↦ ?_, fun h p hp q hq hlt ↦ ?_⟩
  · by_cases hl1 : Sum.inl 1 ∈ Y
    · exact .inl hl1
    · refine .inr ⟨?_, ?_, ?_, ?_⟩
      · obtain ⟨k | k, hwY, hd⟩ := h (![0, 0, 0], 0) (mem_ioDataOf_iff.mpr ⟨by simp, rfl⟩)
          (![1, 1, 0], 1) (mem_ioDataOf_iff.mpr ⟨by simp, rfl⟩) (by decide) <;> fin_cases k
        exacts [hwY, absurd hwY hl1, by simp at hd, by simp at hd, by simp at hd, by simp at hd]
      · obtain ⟨k | k, hwY, hd⟩ := h (![1, 0, 1], 0) (mem_ioDataOf_iff.mpr ⟨by simp, rfl⟩)
          (![0, 1, 1], 1) (mem_ioDataOf_iff.mpr ⟨by simp, rfl⟩) (by decide) <;> fin_cases k
        exacts [by simp at hd, absurd hwY hl1, by simp at hd, hwY, by simp at hd, by simp at hd]
      · obtain ⟨k | k, hwY, hd⟩ := h (![0, 0, 0], 0) (mem_ioDataOf_iff.mpr ⟨by simp, rfl⟩)
          (![0, 1, 1], 1) (mem_ioDataOf_iff.mpr ⟨by simp, rfl⟩) (by decide) <;> fin_cases k
        exacts [by simp at hd, absurd hwY hl1, hwY, by simp at hd, by simp at hd, by simp at hd]
      · obtain ⟨k | k, hwY, hd⟩ := h (![1, 0, 1], 0) (mem_ioDataOf_iff.mpr ⟨by simp, rfl⟩)
          (![1, 1, 0], 1) (mem_ioDataOf_iff.mpr ⟨by simp, rfl⟩) (by decide) <;> fin_cases k
        exacts [by simp at hd, absurd hwY hl1, by simp at hd, by simp at hd, by simp at hd, hwY]
  · obtain ⟨hs₁, ht₁⟩ := mem_ioDataOf_iff.mp hp
    obtain ⟨hs₂, ht₂⟩ := mem_ioDataOf_iff.mp hq
    have hlt' : type2SingleSignedWitnessTarget p.1 < type2SingleSignedWitnessTarget q.1 :=
      ht₁.symm ▸ ht₂.symm ▸ hlt
    rcases p with ⟨s₁, _⟩; rcases q with ⟨s₂, _⟩
    dsimp only at hs₁ hs₂ hlt' ⊢
    rw [mem_type2SingleSignedWitnessInputs_iff] at hs₁ hs₂
    rcases h with hl1 | ⟨hl0, hr0, hl2, hr2⟩
    · rcases hs₁ with rfl | rfl | rfl | rfl <;> rcases hs₂ with rfl | rfl | rfl | rfl <;>
        try (exfalso; revert hlt'; decide)
      all_goals exact ⟨Sum.inl 1, hl1, by simp⟩
    · rcases hs₁ with rfl | rfl | rfl | rfl <;> rcases hs₂ with rfl | rfl | rfl | rfl <;>
        try (exfalso; revert hlt'; decide)
      exacts [⟨Sum.inl 0, hl0, by simp⟩, ⟨Sum.inl 2, hl2, by simp⟩,
        ⟨Sum.inr 2, hr2, by simp⟩, ⟨Sum.inr 0, hr0, by simp⟩]

private lemma extMinSets_type2SingleSignedWitness :
    extMinSets (ioDataOf type2SingleSignedWitnessInputs type2SingleSignedWitnessTarget) =
      {{Sum.inl 1}, {Sum.inl 0, Sum.inr 0, Sum.inl 2, Sum.inr 2}} := by
  ext W; rw [mem_extMinSets_iff, minimal_iff]
  simp only [type2SingleSignedWitness_hitting_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hW, hmin⟩ ↦ ?_, ?_⟩
  · rcases hW with hl1 | ⟨hl0, hr0, hl2, hr2⟩
    · exact .inl (hmin (.inl (by simp)) (by rintro _ rfl; exact hl1))
    · exact .inr (hmin (.inr ⟨by simp, by simp, by simp, by simp⟩)
        (by rintro _ (rfl | rfl | rfl | rfl); exacts [hl0, hr0, hl2, hr2]))
  · rintro (rfl | rfl)
    · refine ⟨.inl (by simp), fun Y hY hYW ↦ Set.Subset.antisymm ?_ hYW⟩
      rintro _ rfl; exact hY.elim id fun ⟨hl0, _, _, _⟩ ↦ absurd (hYW hl0) (by decide)
    · refine ⟨.inr ⟨by simp, by simp, by simp, by simp⟩,
        fun Y hY hYW ↦ Set.Subset.antisymm ?_ hYW⟩
      rintro _ (rfl | rfl | rfl | rfl) <;> rcases hY with hl1 | ⟨hl0, hr0, hl2, hr2⟩
      exacts [absurd (hYW hl1) (by decide), hl0, absurd (hYW hl1) (by decide), hr0,
        absurd (hYW hl1) (by decide), hl2, absurd (hYW hl1) (by decide), hr2]

/-- Over any field $K$, `extendedDataIdeal K` for `type2SingleSignedWitnessInputs` and
`type2SingleSignedWitnessTarget` is not prime. -/
theorem not_isPrime_extendedDataIdeal_type2SingleSignedWitness (K : Type*) [Field K] :
    ¬ (extendedDataIdeal K
      (ioDataOf type2SingleSignedWitnessInputs type2SingleSignedWitnessTarget)).IsPrime := by
  intro hprime
  obtain ⟨W, hW, _⟩ := exists_extMinSets_eq_singleton_of_isPrime hprime
  rw [extMinSets_type2SingleSignedWitness] at hW
  have hmem1 : ({Sum.inl 1} : Set (Fin 3 ⊕ Fin 3)) ∈ ({W} : Set _) :=
    hW ▸ Set.mem_insert _ _
  have hmem2 : ({Sum.inl 0, Sum.inr 0, Sum.inl 2, Sum.inr 2} : Set (Fin 3 ⊕ Fin 3)) ∈
      ({W} : Set _) := hW ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _)
  have heq : ({Sum.inl 1} : Set (Fin 3 ⊕ Fin 3)) =
      {Sum.inl 0, Sum.inr 0, Sum.inl 2, Sum.inr 2} :=
    (Set.mem_singleton_iff.mp hmem1).trans (Set.mem_singleton_iff.mp hmem2).symm
  have h1in : (Sum.inl 1 : Fin 3 ⊕ Fin 3) ∈
      ({Sum.inl 0, Sum.inr 0, Sum.inl 2, Sum.inr 2} : Set _) :=
    heq ▸ Set.mem_singleton _
  simp at h1in

/-- Despite `extendedDataIdeal` being non-prime, `type2SingleSignedWitnessInputs` with
`type2SingleSignedWitnessTarget` has the unique signed min-set `{{Sum.inl 1}}`. -/
theorem signedMinSets_type2SingleSignedWitness :
    signedMinSets (ioDataOf type2SingleSignedWitnessInputs type2SingleSignedWitnessTarget) =
      {{Sum.inl 1}} := by
  rw [signedMinSets_eq_sep_extMinSets, extMinSets_type2SingleSignedWitness]
  have hcf1 : IsSignConflictFree ({Sum.inl 1} : Set (Fin 3 ⊕ Fin 3)) := by
    intro k ⟨hl, hr⟩; fin_cases k <;> simp at hl hr
  have hncf2 : ¬ IsSignConflictFree
      ({Sum.inl 0, Sum.inr 0, Sum.inl 2, Sum.inr 2} : Set (Fin 3 ⊕ Fin 3)) :=
    fun h ↦ h 0 ⟨by simp, by simp⟩
  ext W
  change (W ∈ ({{Sum.inl 1}, {Sum.inl 0, Sum.inr 0, Sum.inl 2, Sum.inr 2}} : Set _) ∧
    IsSignConflictFree W) ↔ W ∈ ({{Sum.inl 1}} : Set _)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨hW, hcf⟩ ↦ hW.elim id fun h2 ↦ absurd (h2 ▸ hcf) hncf2,
    fun hW ↦ ⟨.inl hW, hW ▸ hcf1⟩⟩

/-- The dataset `ioDataOf type2SingleSignedWitnessInputs type2SingleSignedWitnessTarget` has
exactly one signed min-set (`ncard = 1`). -/
theorem ncard_signedMinSets_type2SingleSignedWitness :
    (signedMinSets (ioDataOf type2SingleSignedWitnessInputs type2SingleSignedWitnessTarget)).ncard =
      1 := by
  rw [signedMinSets_type2SingleSignedWitness, Set.ncard_singleton]

/-- Four-point ternary input set
$\{(1,0,0), (1,1,0), (1,2,0), (1,2,2)\} \subseteq \mathrm{Fin}(3)^3$ of extended Type 3a. -/
def example311Inputs : Set (Fin 3 → Fin 3) :=
  {![1, 0, 0], ![1, 1, 0], ![1, 2, 0], ![1, 2, 2]}
lemma example311Inputs_def :
    example311Inputs = {![1, 0, 0], ![1, 1, 0], ![1, 2, 0], ![1, 2, 2]} := rfl
@[simp, grind =] lemma mem_example311Inputs_iff {x : Fin 3 → Fin 3} :
    x ∈ example311Inputs ↔
      x = ![1, 0, 0] ∨ x = ![1, 1, 0] ∨ x = ![1, 2, 0] ∨ x = ![1, 2, 2] := by
  simp [example311Inputs_def]

/-- Exact candidate extended supports of `example311Inputs`:
$\{\{x_1\}, \{\overline{x_1}\}, \{x_2\}, \{\overline{x_2}\}, \{x_1, x_2\},
\{\overline{x_1}, \overline{x_2}\}\}$. -/
theorem candidateExtSupports_example311Inputs :
    candidateExtSupports example311Inputs =
      {{Sum.inl 1}, {Sum.inr 1}, {Sum.inl 2}, {Sum.inr 2},
        {Sum.inl 1, Sum.inl 2}, {Sum.inr 1, Sum.inr 2}} := by
  ext σ; simp only [mem_candidateExtSupports_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨s₁, hs₁, s₂, hs₂, hne, rfl⟩
    rw [mem_example311Inputs_iff] at hs₁ hs₂
    rcases hs₁ with rfl | rfl | rfl | rfl <;> rcases hs₂ with rfl | rfl | rfl | rfl
    · exact absurd rfl hne
    · exact .inl (toFinset_extDiff _ _ _ (by decide) (by decide))
    · exact .inl (toFinset_extDiff _ _ _ (by decide) (by decide))
    · exact .inr (.inr (.inr (.inr (.inl (toFinset_extDiff _ _ _ (by decide) (by decide))))))
    · exact .inr (.inl (toFinset_extDiff _ _ _ (by decide) (by decide)))
    · exact absurd rfl hne
    · exact .inl (toFinset_extDiff _ _ _ (by decide) (by decide))
    · exact .inr (.inr (.inr (.inr (.inl (toFinset_extDiff _ _ _ (by decide) (by decide))))))
    · exact .inr (.inl (toFinset_extDiff _ _ _ (by decide) (by decide)))
    · exact .inr (.inl (toFinset_extDiff _ _ _ (by decide) (by decide)))
    · exact absurd rfl hne
    · exact .inr (.inr (.inl (toFinset_extDiff _ _ _ (by decide) (by decide))))
    · exact .inr (.inr (.inr (.inr (.inr (toFinset_extDiff _ _ _ (by decide) (by decide))))))
    · exact .inr (.inr (.inr (.inr (.inr (toFinset_extDiff _ _ _ (by decide) (by decide))))))
    · exact .inr (.inr (.inr (.inl (toFinset_extDiff _ _ _ (by decide) (by decide)))))
    · exact absurd rfl hne
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨![1, 0, 0], by simp, ![1, 1, 0], by simp, by decide,
        (toFinset_extDiff _ _ _ (by decide) (by decide)).symm⟩
    · exact ⟨![1, 1, 0], by simp, ![1, 0, 0], by simp, by decide,
        (toFinset_extDiff _ _ _ (by decide) (by decide)).symm⟩
    · exact ⟨![1, 2, 0], by simp, ![1, 2, 2], by simp, by decide,
        (toFinset_extDiff _ _ _ (by decide) (by decide)).symm⟩
    · exact ⟨![1, 2, 2], by simp, ![1, 2, 0], by simp, by decide,
        (toFinset_extDiff _ _ _ (by decide) (by decide)).symm⟩
    · exact ⟨![1, 0, 0], by simp, ![1, 2, 2], by simp, by decide,
        (toFinset_extDiff _ _ _ (by decide) (by decide)).symm⟩
    · exact ⟨![1, 2, 2], by simp, ![1, 0, 0], by simp, by decide,
        (toFinset_extDiff _ _ _ (by decide) (by decide)).symm⟩

/-- `example311Inputs` is not of extended Type 1 because $\{x_1, x_2\} \in \mathcal{M}_\Omega$. -/
theorem not_isExtType1_example311Inputs : ¬ IsExtType1 example311Inputs := by
  intro h1
  have hcard := h1 ({Sum.inl 1, Sum.inl 2} : Finset (Fin 3 ⊕ Fin 3))
    (by rw [candidateExtSupports_example311Inputs]; simp)
  revert hcard; decide

/-- `example311Inputs` is not of extended Type 2 because every bivariate candidate support contains
a singleton candidate support. -/
theorem not_isExtType2_example311Inputs : ¬ IsExtType2 example311Inputs := by
  rintro ⟨σ, hσ, hcard, hno⟩
  rw [candidateExtSupports_example311Inputs] at hσ
  rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl
  · simp at hcard
  · simp at hcard
  · simp at hcard
  · simp at hcard
  · exact hno (Sum.inl 1) (by simp) (by rw [candidateExtSupports_example311Inputs]; simp)
  · exact hno (Sum.inr 1) (by simp) (by rw [candidateExtSupports_example311Inputs]; simp)

/-- Over any integral domain $R$, `example311Inputs` satisfies `IsExtType3a R`: every bivariate
generator $x_1 x_2$ or $\overline{x_1}\,\overline{x_2}$ of `extendedDataIdeal R` is divisible by a
univariate generator via transitivity across $s_3 = (1, 2, 0)$. -/
theorem isExtType3a_example311Inputs (R : Type*) [CommRing R] [IsDomain R] :
    IsExtType3a R example311Inputs := by
  refine ⟨fun σ hσ hcard ↦ by
      by_contra! hno; exact not_isExtType2_example311Inputs ⟨σ, hσ, hcard, hno⟩,
    fun T ↦ ?_⟩
  let M : Set (Finset (Fin 3 ⊕ Fin 3)) :=
    {σ | ∃ x ∈ example311Inputs, ∃ y ∈ example311Inputs, T x < T y ∧
      σ = (extendedDiffSet x y).toFinite.toFinset}
  have hIM : extendedDataIdeal R (ioDataOf example311Inputs T) =
      Ideal.span (squarefreeMonomial R '' M) := by
    rw [extendedDataIdeal_def]; congr 1; ext m
    simp only [Set.mem_ofPred_eq, Set.mem_image, M, extendedMonomial_def, mem_ioDataOf_iff]
    exact ⟨fun ⟨p, ⟨hpV, hpT⟩, q, ⟨hqV, hqT⟩, hlt, hm⟩ ↦
        ⟨_, ⟨p.1, hpV, q.1, hqV, hpT.symm ▸ hqT.symm ▸ hlt, rfl⟩, hm.symm⟩,
      fun ⟨_, ⟨x, hx, y, hy, hlt, rfl⟩, hm⟩ ↦
        ⟨(x, T x), ⟨hx, rfl⟩, (y, T y), ⟨hy, rfl⟩, hlt, hm.symm⟩⟩
  rw [isPrime_iff_exists_card_one_dvd_of_span_squarefreeMonomial
    (extendedDataIdeal_ioDataOf_ne_top R example311Inputs T) hIM]
  rintro m ⟨x, hx, y, hy, hlt, rfl⟩ hcard
  have hd13 := toFinset_extDiff (![1, 0, 0] : Fin 3 → Fin 3) ![1, 2, 0] {Sum.inl 1}
    (by decide) (by decide)
  have hd23 := toFinset_extDiff (![1, 1, 0] : Fin 3 → Fin 3) ![1, 2, 0] {Sum.inl 1}
    (by decide) (by decide)
  have hd34 := toFinset_extDiff (![1, 2, 0] : Fin 3 → Fin 3) ![1, 2, 2] {Sum.inl 2}
    (by decide) (by decide)
  have hd31 := toFinset_extDiff (![1, 2, 0] : Fin 3 → Fin 3) ![1, 0, 0] {Sum.inr 1}
    (by decide) (by decide)
  have hd32 := toFinset_extDiff (![1, 2, 0] : Fin 3 → Fin 3) ![1, 1, 0] {Sum.inr 1}
    (by decide) (by decide)
  have hd43 := toFinset_extDiff (![1, 2, 2] : Fin 3 → Fin 3) ![1, 2, 0] {Sum.inr 2}
    (by decide) (by decide)
  rw [mem_example311Inputs_iff] at hx hy
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
  · exact absurd hlt (lt_irrefl _)
  · rw [toFinset_extDiff _ _ {Sum.inl 1} (by decide) (by decide)] at hcard; simp at hcard
  · rw [hd13] at hcard; simp at hcard
  · rw [toFinset_extDiff _ _ {Sum.inl 1, Sum.inl 2} (by decide) (by decide)]
    by_cases h13 : T ![1, 0, 0] < T ![1, 2, 0]
    · exact ⟨{Sum.inl 1}, ⟨![1, 0, 0], by simp, ![1, 2, 0], by simp, h13, hd13.symm⟩,
        by simp, squarefreeMonomial_dvd_of_subset R (by simp)⟩
    · exact ⟨{Sum.inl 2}, ⟨![1, 2, 0], by simp, ![1, 2, 2], by simp,
        lt_of_le_of_lt (not_lt.mp h13) hlt, hd34.symm⟩,
        by simp, squarefreeMonomial_dvd_of_subset R (by simp)⟩
  · rw [toFinset_extDiff _ _ {Sum.inr 1} (by decide) (by decide)] at hcard; simp at hcard
  · exact absurd hlt (lt_irrefl _)
  · rw [hd23] at hcard; simp at hcard
  · rw [toFinset_extDiff _ _ {Sum.inl 1, Sum.inl 2} (by decide) (by decide)]
    by_cases h23 : T ![1, 1, 0] < T ![1, 2, 0]
    · exact ⟨{Sum.inl 1}, ⟨![1, 1, 0], by simp, ![1, 2, 0], by simp, h23, hd23.symm⟩,
        by simp, squarefreeMonomial_dvd_of_subset R (by simp)⟩
    · exact ⟨{Sum.inl 2}, ⟨![1, 2, 0], by simp, ![1, 2, 2], by simp,
        lt_of_le_of_lt (not_lt.mp h23) hlt, hd34.symm⟩,
        by simp, squarefreeMonomial_dvd_of_subset R (by simp)⟩
  · rw [hd31] at hcard; simp at hcard
  · rw [hd32] at hcard; simp at hcard
  · exact absurd hlt (lt_irrefl _)
  · rw [hd34] at hcard; simp at hcard
  · rw [toFinset_extDiff _ _ {Sum.inr 1, Sum.inr 2} (by decide) (by decide)]
    by_cases h43 : T ![1, 2, 2] < T ![1, 2, 0]
    · exact ⟨{Sum.inr 2}, ⟨![1, 2, 2], by simp, ![1, 2, 0], by simp, h43, hd43.symm⟩,
        by simp, squarefreeMonomial_dvd_of_subset R (by simp)⟩
    · exact ⟨{Sum.inr 1}, ⟨![1, 2, 0], by simp, ![1, 0, 0], by simp,
        lt_of_le_of_lt (not_lt.mp h43) hlt, hd31.symm⟩,
        by simp, squarefreeMonomial_dvd_of_subset R (by simp)⟩
  · rw [toFinset_extDiff _ _ {Sum.inr 1, Sum.inr 2} (by decide) (by decide)]
    by_cases h43 : T ![1, 2, 2] < T ![1, 2, 0]
    · exact ⟨{Sum.inr 2}, ⟨![1, 2, 2], by simp, ![1, 2, 0], by simp, h43, hd43.symm⟩,
        by simp, squarefreeMonomial_dvd_of_subset R (by simp)⟩
    · exact ⟨{Sum.inr 1}, ⟨![1, 2, 0], by simp, ![1, 1, 0], by simp,
        lt_of_le_of_lt (not_lt.mp h43) hlt, hd32.symm⟩,
        by simp, squarefreeMonomial_dvd_of_subset R (by simp)⟩
  · rw [hd43] at hcard; simp at hcard
  · exact absurd hlt (lt_irrefl _)

/-- Every output assignment $T : (\mathrm{Fin}(3) \to \mathrm{Fin}(3)) \to \mathrm{Fin}(3)$ on
`example311Inputs` admits at most one signed min-set. -/
theorem subsingleton_signedMinSets_example311Inputs (T : (Fin 3 → Fin 3) → Fin 3) :
    (signedMinSets (ioDataOf example311Inputs T)).Subsingleton :=
  subsingleton_signedMinSets_ioDataOf_of_isExtType1_or_isExtType3a
    (.inr (isExtType3a_example311Inputs ℤ)) T

private lemma unsignedMinSets_eq_singleton_of_isPrime {R ι α β : Type*} [CommRing R] [IsDomain R]
    [Finite ι] [Nonempty β] {D : Set ((ι → α) × β)}
    (hprime : (unsignedDataIdeal R D).IsPrime) :
    ∃ U : Set ι, unsignedMinSets D = {U} := by
  classical
  obtain ⟨U, hIU⟩ := (exists_eq_coordVarIdeal_iff_isPrime
    (isSquarefreeMonomialIdeal_unsignedDataIdeal R D)).mpr hprime
  have ht : (stanleyReisnerIdeal R (unsignedDisposableComplex D)).IsMinimalPrimaryDecomposition
      {coordVarIdeal R U} := by
    rw [stanleyReisnerIdeal_unsignedDisposableComplex R D]
    exact hIU ▸ isMinimalPrimaryDecomposition_singleton_of_isPrime (hIU ▸ hprime)
  have heq1 := eq_of_isMinimalPrimaryDecomposition_stanleyReisnerIdeal ht
  have heq2 := eq_of_isMinimalPrimaryDecomposition_stanleyReisnerIdeal
    (stanleyReisnerIdeal_unsignedDisposableComplex R D ▸
      isMinimalPrimaryDecomposition_unsignedDataIdeal R D)
  have himg : (unsignedMinSets D).toFinite.toFinset.image (coordVarIdeal R) =
      {coordVarIdeal R U} := heq2.trans heq1.symm
  refine ⟨U, ?_⟩
  ext U'
  have hmem : coordVarIdeal R U' ∈ (unsignedMinSets D).toFinite.toFinset.image (coordVarIdeal R) ↔
      coordVarIdeal R U' ∈ ({coordVarIdeal R U} : Finset _) := by
    rw [himg]
  simpa [(coordVarIdeal_injective R).eq_iff] using hmem

/-- Over an integral domain $R$ and nonempty output alphabet $\beta$, if an input set $V$ is of
unsigned Type 1 or unsigned Type 3a, then `ioDataOf V T` has a unique unsigned min-set for every
output assignment $T : (\iota \to \alpha) \to \beta$. -/
theorem existsUnique_isUnsignedMinSet_ioDataOf_of_isUnsignedType1_or_isUnsignedType3a
    {R ι α β : Type*} [CommRing R] [IsDomain R] [Finite ι] [Nonempty β] {V : Set (ι → α)}
    (hV : IsUnsignedType1 V ∨ IsUnsignedType3a R β V) (T : (ι → α) → β) :
    ∃! U, IsUnsignedMinSet (ioDataOf V T) U := by
  have h3a : IsUnsignedType3a R β V := hV.elim (fun h1 ↦ h1.isUnsignedType3a R β) id
  obtain ⟨U, hU⟩ := unsignedMinSets_eq_singleton_of_isPrime (h3a.2 T)
  refine ⟨U, ?_, fun U' hU' ↦ ?_⟩
  · change U ∈ unsignedMinSets (ioDataOf V T); rw [hU]; simp
  · have hmem : U' ∈ unsignedMinSets (ioDataOf V T) := hU'
    rw [hU] at hmem; exact Set.mem_singleton_iff.mp hmem

/-- Cardinality form of algebraic unsigned uniqueness: if $V$ is of unsigned Type 1 or unsigned
Type 3a over an integral domain $R$ and nonempty $\beta$, then
`(unsignedMinSets (ioDataOf V T)).ncard = 1` for every $T : (\iota \to \alpha) \to \beta$. -/
theorem ncard_unsignedMinSets_ioDataOf_eq_one_of_isUnsignedType1_or_isUnsignedType3a
    {R ι α β : Type*} [CommRing R] [IsDomain R] [Finite ι] [Nonempty β] {V : Set (ι → α)}
    (hV : IsUnsignedType1 V ∨ IsUnsignedType3a R β V) (T : (ι → α) → β) :
    (unsignedMinSets (ioDataOf V T)).ncard = 1 := by
  have h3a : IsUnsignedType3a R β V := hV.elim (fun h1 ↦ h1.isUnsignedType3a R β) id
  obtain ⟨U, hU⟩ := unsignedMinSets_eq_singleton_of_isPrime (h3a.2 T)
  rw [hU, Set.ncard_singleton]

end AlgebraicUniquenessAndBenchmarks

end Papers.arxiv_2212_05348
