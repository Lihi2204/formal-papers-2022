module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Mrinmoy Datta, Trygve Johnsen, "Codes from symmetric
polynomials", arXiv:2201.01930 (v3), https://arxiv.org/abs/2201.01930. Original
paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.InformationTheory.Coding.ExtensionWeightEnumerator
public import Papers.arxiv_2201_01930.TrivariateCase
public import TauCeti.InformationTheory.Coding.Reindex

import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Example 6.1 Over $\mathbb{F}_5$: Projective Line Bounds, Four-Zero Planes, and GHWs

This module completes the formalization of Example 6.1 from Section 6 (,
lines 721–790) of Mrinmoy Datta and Trygve Johnsen, *Codes from symmetric polynomials*
(`arXiv:2201.01930v3`):

1. **Projective line intersection bound and $d_2(\mathcal{C}_3(\mathbb{F}_5)) = 42$**:
   - the first $3$ columns of `f5GeneratorMatrix` are linearly dependent
     (`first_three_columns_dependent_f5GeneratorMatrix`);
   - no $4$ columns of `f5GeneratorMatrix` lie on a common projective line in
     $\mathbb{P}^3(\mathbb{F}_5)$ (`card_collinear_columns_le_three`,
     `ncard_commonOrbitZeros_le_three_of_finrank_eq_two_f5`);
   - complete generalized Hamming weight hierarchies $(4, 7, 9, 10)$ for
     $\mathcal{C}'_3(\mathbb{F}_5)$ and $(24, 42, 54, 60)$ for $\mathcal{C}_3(\mathbb{F}_5)$.
2. **Generator-matrix projective formulation and the $\binom{5}{2} = 10$ four-zero planes**:
   - `f5GeneratorMatrix` is verified as a full-row-rank generator matrix with nonzero columns for
     the reindexed reduced code `TauCeti.reindex (reducedSymmCode (ZMod 5) 3) f5OrbitEquiv`
     (`isGeneratorMatrix_f5GeneratorMatrix`, `linearIndependent_row_f5GeneratorMatrix`,
     `col_ne_zero_f5GeneratorMatrix`), instantiating Lemma 6.2 directly via
     `Projectivization` and `TauCeti.multisetOfCols`
     (`generalizedHammingWeight_reduced_f5_projectivization`,
     `generalizedHammingWeight_reduced_f5_multisetOfCols`);
   - exact count $\binom{5}{2} = 10$ of four-zero planes in $\mathbb{P}(\Sigma_3(\mathbb{F}_5)^*)$
     and $\mathbb{P}^3(\mathbb{F}_5)$ (`higherWeightCount_reducedSymmCode_f5_one_six`,
     `card_fourZeroPlanes_sigmaSubspace_f5`, `card_fourColHyperplanes_f5GeneratorMatrix`,
     `card_fourPointHyperplanes_f5GeneratorMatrix`), together with the unique linear combination
     $W_i + g_{i,j} W_j$ for each pair $i \neq j$ (`existsUnique_subminPlane_of_pair_f5`).

## Main declarations

* `Papers.arxiv_2201_01930.first_three_columns_dependent_f5GeneratorMatrix`,
  `Papers.arxiv_2201_01930.det3`, `Papers.arxiv_2201_01930.f5Submatrix3`,
  `Papers.arxiv_2201_01930.card_collinear_columns_le_three`,
  `Papers.arxiv_2201_01930.ncard_commonOrbitZeros_le_three_of_finrank_eq_two_f5`: projective line
  bound $m_2 = 3$ for $\mathcal{C}'_3(\mathbb{F}_5)$.
* `Papers.arxiv_2201_01930.generalizedHammingWeight_reducedSymmCode_three_two_f5`,
  `Papers.arxiv_2201_01930.generalizedHammingWeights_reducedSymmCode_three_f5`,
  `Papers.arxiv_2201_01930.generalizedHammingWeight_symmCode_three_two_f5`,
  `Papers.arxiv_2201_01930.generalizedHammingWeights_symmCode_three_f5`: complete generalized
  Hamming weight hierarchies of $\mathcal{C}'_3(\mathbb{F}_5)$ and $\mathcal{C}_3(\mathbb{F}_5)$.
* `Papers.arxiv_2201_01930.isGeneratorMatrix_f5GeneratorMatrix`,
  `Papers.arxiv_2201_01930.linearIndependent_row_f5GeneratorMatrix`,
  `Papers.arxiv_2201_01930.col_ne_zero_f5GeneratorMatrix`,
  `Papers.arxiv_2201_01930.generalizedHammingWeight_reduced_f5_projectivization`,
  `Papers.arxiv_2201_01930.generalizedHammingWeight_reduced_f5_multisetOfCols`: generator-matrix
  projective GHW correspondence for $\mathcal{C}'_3(\mathbb{F}_5)$.
* `Papers.arxiv_2201_01930.higherWeightCount_reducedSymmCode_f5_one_six`,
  `Papers.arxiv_2201_01930.card_fourZeroPlanes_sigmaSubspace_f5`,
  `Papers.arxiv_2201_01930.card_fourColHyperplanes_f5GeneratorMatrix`,
  `Papers.arxiv_2201_01930.card_fourPointHyperplanes_f5GeneratorMatrix`,
  `Papers.arxiv_2201_01930.existsUnique_subminPlane_of_pair_f5`: the $\binom{5}{2} = 10$
  subminimal four-zero planes and their Type I pair decomposition.

## Source correspondence

* `main.tex`, Section 6, Example 6.1 (lines 721–790):
  - Projective line bound and weight hierarchies (lines 722–723, 756–788):
    `first_three_columns_dependent_f5GeneratorMatrix`, `f5EvalCoeff_first_three_columns_eq_zero`,
    `det3`, `f5Submatrix3`, `card_collinear_columns_le_three`,
    `card_commonZeroColumns_le_three_of_linearIndependent`,
    `ncard_commonOrbitZeros_le_three_of_finrank_eq_two_f5`,
    `generalizedHammingWeight_reducedSymmCode_three_two_f5`,
    `generalizedHammingWeights_reducedSymmCode_three_f5`,
    `generalizedHammingWeight_symmCode_three_two_f5`,
    `generalizedHammingWeights_symmCode_three_f5`.
  - Generator matrix projective instantiation (lines 730–756):
    `isGeneratorMatrix_f5GeneratorMatrix`, `linearIndependent_row_f5GeneratorMatrix`,
    `col_ne_zero_f5GeneratorMatrix`,
    `generalizedHammingWeight_reduced_f5_projectivization`,
    `generalizedHammingWeight_reduced_f5_multisetOfCols`.
  - Exact count $\binom{5}{2} = 10$ of four-zero planes (lines 764–765):
    `higherWeightCount_reducedSymmCode_f5_one_six`,
    `card_fourZeroPlanes_sigmaSubspace_f5`,
    `card_fourColHyperplanes_f5GeneratorMatrix`,
    `card_fourPointHyperplanes_f5GeneratorMatrix`,
    `existsUnique_subminPlane_of_pair_f5`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2201_01930

local instance instFactPrimeFiveExample : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-! ### 1. Projective line intersection bound and $d_2(\mathcal{C}_3(\mathbb{F}_5)) = 42$ -/

private theorem esymmBasis_equivFun_symm_apply {F : Type*} [Field F] {m : ℕ}
    (a : Fin (m + 1) → F) :
    (esymmBasis F m).equivFun.symm a = ⟨sigmaPoly a, sigmaPoly_mem_sigmaSubspace a⟩ := by
  apply Subtype.ext
  change ((esymmBasis F m).equivFun.symm a : MvPolynomial (Fin m) F) = sigmaPoly a
  rw [Module.Basis.equivFun_symm_apply, Submodule.coe_sum, sigmaPoly_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [SetLike.val_smul, coe_esymmBasis, MvPolynomial.smul_eq_C_mul]

/-- The first $3$ columns of `f5GeneratorMatrix` satisfy the nontrivial linear dependence relation
$\mathrm{col}_0 + 3\,\mathrm{col}_1 + \mathrm{col}_2 = 0$, equivalently lying on the projective
line $y_0 + 4 y_1 + y_2 = 0,\ y_3 = 0$. -/
theorem first_three_columns_dependent_f5GeneratorMatrix (i : Fin 4) :
    f5GeneratorMatrix i 0 + 3 * f5GeneratorMatrix i 1 + f5GeneratorMatrix i 2 = 0 := by
  rw [f5GeneratorMatrix_eq]
  revert i
  decide

/-- Both `![1, 4, 1, 0]` and `![0, 0, 0, 1]` vanish on the first $3$ columns $P_1, P_2, P_3$ of
`f5GeneratorMatrix`. -/
theorem f5EvalCoeff_first_three_columns_eq_zero :
    ∀ j : Fin 3,
      f5EvalCoeff ![1, 4, 1, 0] (Fin.castLE (by decide) j) = 0 ∧
        f5EvalCoeff ![0, 0, 0, 1] (Fin.castLE (by decide) j) = 0 := by
  decide

/-- Explicit $3 \times 3$ determinant formula over a commutative ring. -/
def det3 {R : Type*} [CommRing R] (M : Fin 3 → Fin 3 → R) : R :=
  M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1) -
    M 0 1 * (M 1 0 * M 2 2 - M 1 2 * M 2 0) +
    M 0 2 * (M 1 0 * M 2 1 - M 1 1 * M 2 0)

private theorem eq_zero_of_det3_ne_zero {F : Type*} [Field F] {M : Fin 3 → Fin 3 → F}
    (hdet : det3 M ≠ 0) {u : Fin 3 → F} (hu : ∀ c : Fin 3, ∑ r : Fin 3, u r * M r c = 0) :
    u = 0 := by
  have h0 := hu 0
  have h1 := hu 1
  have h2 := hu 2
  rw [Fin.sum_univ_three] at h0 h1 h2
  have hu0 : u 0 * det3 M =
      (u 0 * M 0 0 + u 1 * M 1 0 + u 2 * M 2 0) * (M 1 1 * M 2 2 - M 1 2 * M 2 1) -
        (u 0 * M 0 1 + u 1 * M 1 1 + u 2 * M 2 1) * (M 1 0 * M 2 2 - M 1 2 * M 2 0) +
        (u 0 * M 0 2 + u 1 * M 1 2 + u 2 * M 2 2) * (M 1 0 * M 2 1 - M 1 1 * M 2 0) := by
    unfold det3
    ring
  have hu1 : u 1 * det3 M =
      -(u 0 * M 0 0 + u 1 * M 1 0 + u 2 * M 2 0) * (M 0 1 * M 2 2 - M 0 2 * M 2 1) +
        (u 0 * M 0 1 + u 1 * M 1 1 + u 2 * M 2 1) * (M 0 0 * M 2 2 - M 0 2 * M 2 0) -
        (u 0 * M 0 2 + u 1 * M 1 2 + u 2 * M 2 2) * (M 0 0 * M 2 1 - M 0 1 * M 2 0) := by
    unfold det3
    ring
  have hu2 : u 2 * det3 M =
      (u 0 * M 0 0 + u 1 * M 1 0 + u 2 * M 2 0) * (M 0 1 * M 1 2 - M 0 2 * M 1 1) -
        (u 0 * M 0 1 + u 1 * M 1 1 + u 2 * M 2 1) * (M 0 0 * M 1 2 - M 0 2 * M 1 0) +
        (u 0 * M 0 2 + u 1 * M 1 2 + u 2 * M 2 2) * (M 0 0 * M 1 1 - M 0 1 * M 1 0) := by
    unfold det3
    ring
  rw [h0, h1, h2] at hu0 hu1 hu2
  simp only [zero_mul, sub_zero, add_zero, neg_zero] at hu0 hu1 hu2
  ext r
  fin_cases r
  · exact (mul_eq_zero.mp hu0).resolve_right hdet
  · exact (mul_eq_zero.mp hu1).resolve_right hdet
  · exact (mul_eq_zero.mp hu2).resolve_right hdet

/-- The $3 \times 3$ submatrix of `f5ExplicitMatrix` obtained by deleting row $i_3$ and selecting
columns $j_0, j_1, j_2$. -/
def f5Submatrix3 (i₃ : Fin 4) (j₀ j₁ j₂ : Fin 10) : Fin 3 → Fin 3 → ZMod 5 :=
  fun r c ↦ f5ExplicitMatrix (i₃.succAbove r) (![j₀, j₁, j₂] c)

private theorem eq_zero_of_f5EvalCoeff_eq_zero_of_det3_ne_zero {i₃ : Fin 4} {j₀ j₁ j₂ : Fin 10}
    (hdet : det3 (f5Submatrix3 i₃ j₀ j₁ j₂) ≠ 0) {v : Fin 4 → ZMod 5} (hvi₃ : v i₃ = 0)
    (hv0 : f5EvalCoeff v j₀ = 0) (hv1 : f5EvalCoeff v j₁ = 0) (hv2 : f5EvalCoeff v j₂ = 0) :
    v = 0 := by
  have hu : ∀ c : Fin 3, ∑ r : Fin 3, v (i₃.succAbove r) * f5Submatrix3 i₃ j₀ j₁ j₂ r c = 0 := by
    intro c
    have hc : f5EvalCoeff v (![j₀, j₁, j₂] c) = 0 := by
      fin_cases c
      · exact hv0
      · exact hv1
      · exact hv2
    rw [f5EvalCoeff_eq_sum, Fin.sum_univ_succAbove _ i₃, hvi₃, zero_mul, zero_add] at hc
    exact hc
  have hu0 := eq_zero_of_det3_ne_zero hdet hu
  ext i
  by_cases hi : i = i₃
  · subst hi
    exact hvi₃
  · rcases Fin.exists_succAbove_eq hi with ⟨r, rfl⟩
    exact congr_fun hu0 r

private theorem not_linearIndependent_of_f5EvalCoeff_eq_zero_of_det3_ne_zero {i₃ : Fin 4}
    {j₀ j₁ j₂ : Fin 10} (hdet : det3 (f5Submatrix3 i₃ j₀ j₁ j₂) ≠ 0)
    {a a' : Fin 4 → ZMod 5}
    (ha0 : f5EvalCoeff a j₀ = 0) (ha1 : f5EvalCoeff a j₁ = 0) (ha2 : f5EvalCoeff a j₂ = 0)
    (ha'0 : f5EvalCoeff a' j₀ = 0) (ha'1 : f5EvalCoeff a' j₁ = 0) (ha'2 : f5EvalCoeff a' j₂ = 0) :
    ¬ LinearIndependent (ZMod 5) ![a, a'] := by
  intro hli
  let v : Fin 4 → ZMod 5 := a' i₃ • a - a i₃ • a'
  have heval_sub : ∀ j : Fin 10,
      f5EvalCoeff v j = a' i₃ * f5EvalCoeff a j - a i₃ * f5EvalCoeff a' j := fun j ↦ by
    simp only [f5EvalCoeff_eq_sum, v, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, mul_assoc,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hv_zero : v = 0 :=
    eq_zero_of_f5EvalCoeff_eq_zero_of_det3_ne_zero hdet
      (by simp [v, mul_comm])
      (by simp [heval_sub, ha0, ha'0])
      (by simp [heval_sub, ha1, ha'1])
      (by simp [heval_sub, ha2, ha'2])
  have hlin : ∑ k : Fin 2, (![a' i₃, -a i₃] k) • (![a, a'] k) = 0 := by
    rw [Fin.sum_univ_two]
    simpa [v, sub_eq_add_neg, neg_smul] using hv_zero
  rw [Fintype.linearIndependent_iff] at hli
  have ha'i₃ : a' i₃ = 0 := hli ![a' i₃, -a i₃] hlin 0
  have hai₃ : a i₃ = 0 := neg_eq_zero.mp (hli ![a' i₃, -a i₃] hlin 1)
  have ha_zero : a = 0 :=
    eq_zero_of_f5EvalCoeff_eq_zero_of_det3_ne_zero hdet hai₃ ha0 ha1 ha2
  have h10 : (1 : ZMod 5) = 0 :=
    hli ![1, 0] (by rw [Fin.sum_univ_two]; simp [ha_zero]) 0
  exact one_ne_zero h10

/-- For every pair of distinct column indices $(j_0, j_1)$, at most $3$ columns
$j_2 \in \mathrm{Fin}\ 10$ have all four $3 \times 3$ minors of columns $(j_0, j_1, j_2)$ equal to
zero, proving that no $4$ columns of `f5GeneratorMatrix` lie on a common projective line in
$\mathbb{P}^3(\mathbb{F}_5)$. -/
theorem card_collinear_columns_le_three (j₀ j₁ : Fin 10) (hne : j₀ ≠ j₁) :
    (Finset.univ.filter (fun j₂ : Fin 10 ↦
      ∀ i₃ : Fin 4, det3 (f5Submatrix3 i₃ j₀ j₁ j₂) = 0)).card ≤ 3 := by
  revert j₁ hne
  fin_cases j₀ <;> decide

/-- For any two linearly independent coefficient vectors
$a, a' : \mathrm{Fin}\ 4 \to \mathrm{ZMod}\ 5$, at most $3$ of the $10$ column points $P_j$ vanish
simultaneously on both $a$ and $a'$. -/
theorem card_commonZeroColumns_le_three_of_linearIndependent {a a' : Fin 4 → ZMod 5}
    (hli : LinearIndependent (ZMod 5) ![a, a']) :
    (Finset.univ.filter (fun j : Fin 10 ↦
      f5EvalCoeff a j = 0 ∧ f5EvalCoeff a' j = 0)).card ≤ 3 := by
  let S := Finset.univ.filter (fun j : Fin 10 ↦ f5EvalCoeff a j = 0 ∧ f5EvalCoeff a' j = 0)
  change S.card ≤ 3
  by_cases hS : S.card ≤ 1
  · omega
  · obtain ⟨j₀, hj₀, j₁, hj₁, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    have hsub : S ⊆ Finset.univ.filter (fun j₂ : Fin 10 ↦
        ∀ i₃ : Fin 4, det3 (f5Submatrix3 i₃ j₀ j₁ j₂) = 0) := by
      intro j₂ hj₂
      rw [Finset.mem_filter_univ]
      intro i₃
      by_contra hdet
      have h0 := (Finset.mem_filter.mp hj₀).2
      have h1 := (Finset.mem_filter.mp hj₁).2
      have h2 := (Finset.mem_filter.mp hj₂).2
      exact not_linearIndependent_of_f5EvalCoeff_eq_zero_of_det3_ne_zero hdet
        h0.1 h1.1 h2.1 h0.2 h1.2 h2.2 hli
    exact (Finset.card_le_card hsub).trans (card_collinear_columns_le_three j₀ j₁ hne)

/-- For every $2$-dimensional subspace $W \le \Sigma_3(\mathbb{F}_5)$, at most $3$ orbit points
$Q \in \mathrm{OrbitPoint}\ (\mathrm{ZMod}\ 5)\ 3$ vanish on all of $W$. -/
theorem ncard_commonOrbitZeros_le_three_of_finrank_eq_two_f5
    {W : Submodule (ZMod 5) (sigmaSubspace (ZMod 5) 3)}
    (hW : Module.finrank (ZMod 5) W = 2) :
    ({Q : OrbitPoint (ZMod 5) 3 | ∀ f ∈ W, evalReduced (ZMod 5) 3 f Q = 0} :
      Set (OrbitPoint (ZMod 5) 3)).ncard ≤ 3 := by
  classical
  let b : Module.Basis (Fin 2) (ZMod 5) W := Module.finBasisOfFinrankEq (ZMod 5) W hW
  have hb_li : LinearIndependent (ZMod 5) (fun k : Fin 2 ↦ (b k : sigmaSubspace (ZMod 5) 3)) :=
    b.linearIndependent.map' W.subtype W.ker_subtype
  let a : Fin 4 → ZMod 5 := (esymmBasis (ZMod 5) 3).equivFun (b 0 : sigmaSubspace (ZMod 5) 3)
  let a' : Fin 4 → ZMod 5 := (esymmBasis (ZMod 5) 3).equivFun (b 1 : sigmaSubspace (ZMod 5) 3)
  have hb0 : (b 0 : sigmaSubspace (ZMod 5) 3) = ⟨sigmaPoly a, sigmaPoly_mem_sigmaSubspace a⟩ := by
    rw [← esymmBasis_equivFun_symm_apply a]
    exact ((esymmBasis (ZMod 5) 3).equivFun.symm_apply_apply _).symm
  have hb1 : (b 1 : sigmaSubspace (ZMod 5) 3) = ⟨sigmaPoly a', sigmaPoly_mem_sigmaSubspace a'⟩ := by
    rw [← esymmBasis_equivFun_symm_apply a']
    exact ((esymmBasis (ZMod 5) 3).equivFun.symm_apply_apply _).symm
  have ha_li : LinearIndependent (ZMod 5) ![a, a'] := by
    have hmap := hb_li.map' (esymmBasis (ZMod 5) 3).equivFun.toLinearMap
      (LinearEquiv.ker (esymmBasis (ZMod 5) 3).equivFun)
    have hfun :
        (fun k : Fin 2 ↦ (esymmBasis (ZMod 5) 3).equivFun (b k : sigmaSubspace (ZMod 5) 3)) =
          ![a, a'] := by
      ext k
      fin_cases k <;> rfl
    rwa [← hfun]
  have hsub :
      ({Q : OrbitPoint (ZMod 5) 3 | ∀ f ∈ W, evalReduced (ZMod 5) 3 f Q = 0} :
        Set (OrbitPoint (ZMod 5) 3)).toFinset ⊆
        (Finset.univ.filter (fun j : Fin 10 ↦
          f5EvalCoeff a j = 0 ∧ f5EvalCoeff a' j = 0)).map f5OrbitEquiv.toEmbedding := by
    intro Q hQ
    rw [Set.mem_toFinset, Set.mem_ofPred_eq] at hQ
    rw [Finset.mem_map]
    refine ⟨f5OrbitEquiv.symm Q, ?_, f5OrbitEquiv.apply_symm_apply Q⟩
    rw [Finset.mem_filter_univ]
    have hQ0 := hQ (b 0) (b 0).2
    have hQ1 := hQ (b 1) (b 1).2
    rw [hb0, ← f5OrbitEquiv.apply_symm_apply Q, f5OrbitEquiv_apply,
      evalReduced_sigmaPoly_f5OrbitPoint] at hQ0
    rw [hb1, ← f5OrbitEquiv.apply_symm_apply Q, f5OrbitEquiv_apply,
      evalReduced_sigmaPoly_f5OrbitPoint] at hQ1
    exact ⟨hQ0, hQ1⟩
  rw [Set.ncard_eq_toFinset_card']
  exact ((Finset.card_le_card hsub).trans_eq (Finset.card_map _)).trans
    (card_commonZeroColumns_le_three_of_linearIndependent ha_li)

/-- The second generalized Hamming weight of the reduced trivariate code
$\mathcal{C}'_3(\mathbb{F}_5)$ is $7$. -/
theorem generalizedHammingWeight_reducedSymmCode_three_two_f5 :
    TauCeti.generalizedHammingWeight (reducedSymmCode (ZMod 5) 3) 2 = 7 := by
  have hm : (1 : ℕ) ≤ 3 := by decide
  have hq : 3 < Fintype.card (ZMod 5) := by decide
  apply le_antisymm
  · exact generalizedHammingWeight_reducedSymmCode_le (F := ZMod 5) (m := 3) (r := 2)
      (by decide) (by decide) (by decide)
  · have hr2 : 2 ≤ Module.finrank (ZMod 5) (reducedSymmCode (ZMod 5) 3) := by
      rw [finrank_reducedSymmCode hm hq]
      decide
    rw [TauCeti.le_generalizedHammingWeight_iff hr2]
    intro D hDC hdim
    let W : Submodule (ZMod 5) (sigmaSubspace (ZMod 5) 3) := D.comap (evalReduced (ZMod 5) 3)
    have hmap : W.map (evalReduced (ZMod 5) 3) = D := by
      rw [Submodule.map_comap_eq, inf_eq_right]
      exact hDC
    have hWdim : Module.finrank (ZMod 5) W = 2 := by
      rw [(Submodule.equivMapOfInjective (evalReduced (ZMod 5) 3)
        (evalReduced_injective hm hq) W).finrank_eq, hmap, hdim]
    rw [← hmap, ncard_subcodeSupport_map_evalReduced]
    have hle := ncard_commonOrbitZeros_le_three_of_finrank_eq_two_f5 hWdim
    have hchoose : (Fintype.card (ZMod 5)).choose 3 = 10 := rfl
    omega

/-- The complete generalized Hamming weight hierarchy $(d_1, d_2, d_3, d_4) = (4, 7, 9, 10)$ of
the reduced trivariate code $\mathcal{C}'_3(\mathbb{F}_5)$. -/
theorem generalizedHammingWeights_reducedSymmCode_three_f5 :
    (TauCeti.generalizedHammingWeight (reducedSymmCode (ZMod 5) 3) 1,
     TauCeti.generalizedHammingWeight (reducedSymmCode (ZMod 5) 3) 2,
     TauCeti.generalizedHammingWeight (reducedSymmCode (ZMod 5) 3) 3,
     TauCeti.generalizedHammingWeight (reducedSymmCode (ZMod 5) 3) 4) = (4, 7, 9, 10) := by
  have hd1 := generalizedHammingWeight_reducedSymmCode_three_one (F := ZMod 5) (by decide)
  have hd2 := generalizedHammingWeight_reducedSymmCode_three_two_f5
  have hd3 := generalizedHammingWeight_reducedSymmCode_three_three (F := ZMod 5) (by decide)
  have hd4 := generalizedHammingWeight_reducedSymmCode_three_four (F := ZMod 5) (by decide)
  rw [hd1, hd2, hd3, hd4]
  rfl

/-- The second generalized Hamming weight of the trivariate symmetric code
$\mathcal{C}_3(\mathbb{F}_5)$ is $42$. -/
theorem generalizedHammingWeight_symmCode_three_two_f5 :
    TauCeti.generalizedHammingWeight (symmCode (ZMod 5) 3) 2 = 42 := by
  rw [generalizedHammingWeight_symmCode_eq_factorial_mul,
    generalizedHammingWeight_reducedSymmCode_three_two_f5]
  rfl

/-- The complete generalized Hamming weight hierarchy $(d_1, d_2, d_3, d_4) = (24, 42, 54, 60)$ of
the trivariate symmetric code $\mathcal{C}_3(\mathbb{F}_5)$. -/
theorem generalizedHammingWeights_symmCode_three_f5 :
    (TauCeti.generalizedHammingWeight (symmCode (ZMod 5) 3) 1,
     TauCeti.generalizedHammingWeight (symmCode (ZMod 5) 3) 2,
     TauCeti.generalizedHammingWeight (symmCode (ZMod 5) 3) 3,
     TauCeti.generalizedHammingWeight (symmCode (ZMod 5) 3) 4) = (24, 42, 54, 60) := by
  have hd1 := generalizedHammingWeight_symmCode_three_one (F := ZMod 5) (by decide)
  have hd2 := generalizedHammingWeight_symmCode_three_two_f5
  have hd3 := generalizedHammingWeight_symmCode_three_three (F := ZMod 5) (by decide)
  have hd4 := generalizedHammingWeight_symmCode_three_four (F := ZMod 5) (by decide)
  rw [hd1, hd2, hd3, hd4]
  rfl

/-! ### 2. Generator matrix projective formulation and the $10$ four-zero planes -/

private theorem sigmaSubspace_eq_sum_esymmBasis_three {K : Type*} [Field K]
    (f : sigmaSubspace K 3) (a : Fin 4 → K) (ha : f.1 = sigmaPoly a) :
    f = ∑ i : Fin 4, a i • esymmBasis K 3 i := by
  ext1
  rw [ha, sigmaPoly_def, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Submodule.coe_smul_of_tower, coe_esymmBasis, MvPolynomial.smul_eq_C_mul]

/-- The explicit $4 \times 10$ matrix `f5GeneratorMatrix` is a generator matrix of the reduced code
`reducedSymmCode (ZMod 5) 3` reindexed along `f5OrbitEquiv`. -/
theorem isGeneratorMatrix_f5GeneratorMatrix :
    (TauCeti.reindex (reducedSymmCode (ZMod 5) 3) f5OrbitEquiv).IsGeneratorMatrix
      f5GeneratorMatrix := by
  rw [TauCeti.LinearCode.isGeneratorMatrix_iff_forall]
  constructor
  · rintro c hc
    rw [TauCeti.mem_reindex] at hc
    rcases hc with ⟨x, hx, hxc⟩
    rw [mem_reducedSymmCode] at hx
    rcases hx with ⟨f, rfl⟩
    rcases mem_sigmaSubspace_iff.mp f.2 with ⟨a, ha⟩
    refine ⟨a, funext fun j ↦ ?_⟩
    rw [← hxc j, sigmaSubspace_eq_sum_esymmBasis_three f a ha, map_sum, Finset.sum_apply]
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [f5OrbitEquiv_apply, f5GeneratorMatrix_apply]
  · intro a
    rw [TauCeti.mem_reindex]
    refine ⟨evalReduced (ZMod 5) 3 ⟨sigmaPoly a, sigmaPoly_mem_sigmaSubspace a⟩,
      mem_reducedSymmCode.mpr ⟨⟨sigmaPoly a, sigmaPoly_mem_sigmaSubspace a⟩, rfl⟩, fun j ↦ ?_⟩
    rw [f5OrbitEquiv_apply, evalReduced_sigmaPoly_f5OrbitPoint, f5EvalCoeff_eq_sum]
    simp only [Matrix.vecMul, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [f5GeneratorMatrix_eq]
    rfl

private theorem forall_f5EvalCoeff_eq_zero_imp :
    ∀ a₀ a₁ a₂ a₃ : ZMod 5,
      (∀ j : Fin 10, f5EvalCoeff ![a₀, a₁, a₂, a₃] j = 0) →
        a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0 := by
  decide

/-- The $4$ rows of `f5GeneratorMatrix` are linearly independent over $\mathbb{F}_5$. -/
theorem linearIndependent_row_f5GeneratorMatrix :
    LinearIndependent (ZMod 5) f5GeneratorMatrix.row := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  have hj : ∀ j : Fin 10, f5EvalCoeff ![a 0, a 1, a 2, a 3] j = 0 := fun j ↦ by
    have hcon := congrFun ha j
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, smul_eq_mul,
      Pi.zero_apply] at hcon
    rw [f5EvalCoeff_eq_sum]
    convert hcon using 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmat : f5ExplicitMatrix i j = f5GeneratorMatrix i j := by
      rw [f5GeneratorMatrix_eq]
      rfl
    rw [hmat]
    fin_cases i <;> rfl
  obtain ⟨h0, h1, h2, h3⟩ := forall_f5EvalCoeff_eq_zero_imp (a 0) (a 1) (a 2) (a 3) hj
  intro i
  fin_cases i <;> assumption

/-- Every column of `f5GeneratorMatrix` is nonzero. -/
theorem col_ne_zero_f5GeneratorMatrix (j : Fin 10) : f5GeneratorMatrix.col j ≠ 0 := by
  intro hj
  have h0 : f5GeneratorMatrix 0 j = 0 := congrFun hj 0
  rw [f5GeneratorMatrix_eq] at h0
  have hne :
      (!![1, 1, 1, 1, 1, 1, 1, 1, 1, 1;
          3, 4, 0, 0, 1, 2, 1, 2, 3, 4;
          2, 3, 4, 1, 3, 2, 1, 4, 4, 1;
          0, 0, 0, 0, 0, 0, 1, 3, 2, 4] : Matrix (Fin 4) (Fin 10) (ZMod 5)) 0 j ≠ 0 := by
    clear hj h0
    fin_cases j <;> decide
  exact hne h0

private noncomputable def reindexEquiv (F : Type*) {ι κ : Type*} [Field F] (e : κ ≃ ι) :
    (ι → F) ≃ₗ[F] (κ → F) where
  toFun x j := x (e j)
  invFun y i := y (e.symm i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := funext fun i ↦ by simp
  right_inv y := funext fun j ↦ by simp

private theorem reindex_eq_map_reindexEquiv {F ι κ : Type*} [Field F]
    (C : TauCeti.LinearCode F ι) (e : κ ≃ ι) :
    TauCeti.reindex C e = C.map (reindexEquiv F e).toLinearMap := by
  ext y
  rw [TauCeti.mem_reindex, Submodule.mem_map]
  constructor
  · rintro ⟨x, hx, hxy⟩
    exact ⟨x, hx, funext fun j ↦ hxy j⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, fun _ ↦ rfl⟩

private theorem subcodeSupport_map_reindexEquiv {F ι κ : Type*} [Field F]
    (D : TauCeti.LinearCode F ι) (e : κ ≃ ι) :
    TauCeti.subcodeSupport (D.map (reindexEquiv F e).toLinearMap) =
      e.symm '' TauCeti.subcodeSupport D := by
  ext j
  simp only [TauCeti.mem_subcodeSupport, Submodule.mem_map, Set.mem_image,
    LinearEquiv.coe_coe]
  constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, hcj⟩
    exact ⟨e j, ⟨c, hc, hcj⟩, e.symm_apply_apply j⟩
  · rintro ⟨i, ⟨c, hc, hci⟩, rfl⟩
    refine ⟨reindexEquiv F e c, ⟨c, hc, rfl⟩, ?_⟩
    simpa [reindexEquiv] using hci

private theorem generalizedHammingWeight_reindex {F ι κ : Type*} [Field F]
    (C : TauCeti.LinearCode F ι) (e : κ ≃ ι) (r : ℕ) :
    TauCeti.generalizedHammingWeight (TauCeti.reindex C e) r =
      TauCeti.generalizedHammingWeight C r := by
  rw [TauCeti.generalizedHammingWeight_def, TauCeti.generalizedHammingWeight_def]
  refine congrArg sInf ?_
  ext w
  simp only [Set.mem_ofPred_eq]
  let φ := reindexEquiv F e
  have hC : TauCeti.reindex C e = C.map φ.toLinearMap := reindex_eq_map_reindexEquiv C e
  constructor
  · rintro ⟨D, hDC, hdim, rfl⟩
    let D₀ : TauCeti.LinearCode F ι := D.comap φ.toLinearMap
    have hmap : D₀.map φ.toLinearMap = D := by
      rw [Submodule.map_comap_eq, LinearEquiv.range, top_inf_eq]
    refine ⟨D₀, ?_, ?_, ?_⟩
    · intro x hx
      have hx' : φ x ∈ C.map φ.toLinearMap := hC ▸ hDC hx
      rcases Submodule.mem_map.mp hx' with ⟨y, hy, hyx⟩
      rwa [← φ.injective hyx]
    · have he := LinearEquiv.finrank_map_eq φ D₀
      rw [hmap, hdim] at he
      exact he.symm
    · rw [← hmap, subcodeSupport_map_reindexEquiv D₀ e,
        Set.ncard_image_of_injective _ e.symm.injective]
  · rintro ⟨D₀, hD₀C, hdim₀, rfl⟩
    refine ⟨D₀.map φ.toLinearMap, hC ▸ Submodule.map_mono hD₀C,
      (LinearEquiv.finrank_map_eq φ D₀).trans hdim₀, ?_⟩
    rw [subcodeSupport_map_reindexEquiv D₀ e, Set.ncard_image_of_injective _ e.symm.injective]

/-- Projective-subspace generalized Hamming weight characterization for
$\mathcal{C}'_3(\mathbb{F}_5)$: for $r \le 4$, $d_r(\mathcal{C}'_3(\mathbb{F}_5))$ equals $10$
minus the maximum number of projective column points `[f5GeneratorMatrix.col j]` contained in a
codimension-$r$ subspace of $\mathbb{F}_5^4$. -/
theorem generalizedHammingWeight_reduced_f5_projectivization {r : ℕ} (hr : r ≤ 4) :
    TauCeti.generalizedHammingWeight (reducedSymmCode (ZMod 5) 3) r = 10 -
      sSup {m : ℕ | ∃ S : Submodule (ZMod 5) (Fin 4 → ZMod 5),
        Module.finrank (ZMod 5) S + r = 4 ∧
        (@Finset.filter (Fin 10)
          (fun j : Fin 10 ↦
            (Projectivization.mk (ZMod 5) (f5GeneratorMatrix.col j)
              (col_ne_zero_f5GeneratorMatrix j)).submodule ≤ S)
          (Classical.decPred _) Finset.univ).card = m} := by
  have hr' : r ≤ Module.finrank (ZMod 5)
      (TauCeti.reindex (reducedSymmCode (ZMod 5) 3) f5OrbitEquiv) := by
    rw [TauCeti.finrank_reindex, finrank_reducedSymmCode (by decide) (by decide)]
    exact hr
  rw [← generalizedHammingWeight_reindex (reducedSymmCode (ZMod 5) 3) f5OrbitEquiv r,
    CodingTheory.generalizedHammingWeight_eq_card_sub_sSup_projectivization
      isGeneratorMatrix_f5GeneratorMatrix linearIndependent_row_f5GeneratorMatrix
      col_ne_zero_f5GeneratorMatrix hr',
    Fintype.card_fin, Fintype.card_fin]

/-- Projective multiset generalized Hamming weight characterization for
$\mathcal{C}'_3(\mathbb{F}_5)$. -/
theorem generalizedHammingWeight_reduced_f5_multisetOfCols {r : ℕ} (hr : r ≤ 4) :
    ∃ _ : Fintype (Projectivization (ZMod 5) (Fin 4 → ZMod 5)),
      TauCeti.generalizedHammingWeight (reducedSymmCode (ZMod 5) 3) r = 10 -
        sSup {m : ℕ | ∃ S : Submodule (ZMod 5) (Fin 4 → ZMod 5),
          Module.finrank (ZMod 5) S + r = 4 ∧
          (TauCeti.multisetOfCols f5GeneratorMatrix).evalSubspace S = m} := by
  let _ : Fintype (Projectivization (ZMod 5) (Fin 4 → ZMod 5)) := Fintype.ofFinite _
  refine ⟨inferInstance, ?_⟩
  have hr' : r ≤ Module.finrank (ZMod 5)
      (TauCeti.reindex (reducedSymmCode (ZMod 5) 3) f5OrbitEquiv) := by
    rw [TauCeti.finrank_reindex, finrank_reducedSymmCode (by decide) (by decide)]
    exact hr
  rw [← generalizedHammingWeight_reindex (reducedSymmCode (ZMod 5) 3) f5OrbitEquiv r,
    CodingTheory.generalizedHammingWeight_eq_card_sub_sSup_evalSubspace_multisetOfCols
      isGeneratorMatrix_f5GeneratorMatrix linearIndependent_row_f5GeneratorMatrix
      col_ne_zero_f5GeneratorMatrix hr' inferInstance,
    Fintype.card_fin]

/-- The reduced trivariate code $\mathcal{C}'_3(\mathbb{F}_5)$ has exactly $\binom{5}{2} = 10$
one-dimensional subcodes of support weight $6$ (equivalently, $4$ common zeros). -/
theorem higherWeightCount_reducedSymmCode_f5_one_six :
    CodingTheory.higherWeightCount (reducedSymmCode (ZMod 5) 3) 1 6 = (5 : ℕ).choose 2 := by
  classical
  have hmul := CodingTheory.mul_higherWeightCount_one (reducedSymmCode (ZMod 5) 3)
    (by decide : (6 : ℕ) ≠ 0)
  let S := (reducedSymmCode (ZMod 5) 3 : Set (OrbitPoint (ZMod 5) 3 → ZMod 5))
  let hS : S.Finite := Set.toFinite S
  have hwt : S.weightDistribution 6 = 40 := by
    rw [Set.weightDistribution_eq_card_filter hS,
      ← card_subminWeightCodewords_reducedSymmCode_f5]
    refine (Finset.card_bij (fun c _ ↦ c.1) ?_ ?_ ?_).symm
    · intro c hc
      rw [Finset.mem_filter_univ] at hc
      exact Finset.mem_filter.mpr ⟨hS.mem_toFinset.mpr c.2, hc⟩
    · intro _ _ _ _ h
      exact Subtype.ext h
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxC, hxw⟩
      exact ⟨⟨x, hS.mem_toFinset.mp hxC⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxw⟩, rfl⟩
  change (Fintype.card (ZMod 5) - 1) *
    CodingTheory.higherWeightCount (reducedSymmCode (ZMod 5) 3) 1 6 = S.weightDistribution 6
      at hmul
  rw [hwt, ZMod.card 5] at hmul
  have hchoose : (5 : ℕ).choose 2 = 10 := rfl
  omega

/-- There are exactly $\binom{5}{2} = 10$ planes in $\mathbb{P}(\Sigma_3(\mathbb{F}_5)^*)$
(one-dimensional subspaces $W \le \Sigma_3(\mathbb{F}_5)$) vanishing on exactly $4$ of the $10$
orbit points of $\mathbb{A}_D(\mathbb{F}_5)^3$. -/
theorem card_fourZeroPlanes_sigmaSubspace_f5 :
    Set.ncard
      {W : Submodule (ZMod 5) (sigmaSubspace (ZMod 5) 3) |
        Module.finrank (ZMod 5) W = 1 ∧
        ({Q : OrbitPoint (ZMod 5) 3 |
          ∀ f ∈ W, evalReduced (ZMod 5) 3 f Q = 0} :
          Set (OrbitPoint (ZMod 5) 3)).ncard = 4} =
      (5 : ℕ).choose 2 := by
  classical
  let _ : Finite (sigmaSubspace (ZMod 5) 3) :=
    Finite.of_equiv (Fin 4 → ZMod 5) (esymmBasis (ZMod 5) 3).equivFun.symm.toEquiv
  let _ : Finite (Submodule (ZMod 5) (sigmaSubspace (ZMod 5) 3)) :=
    Finite.of_injective SetLike.coe SetLike.coe_injective
  let _ : Finite (TauCeti.LinearCode (ZMod 5) (OrbitPoint (ZMod 5) 3)) :=
    Finite.of_injective SetLike.coe SetLike.coe_injective
  let _ := Fintype.ofFinite (Submodule (ZMod 5) (sigmaSubspace (ZMod 5) 3))
  let _ := Fintype.ofFinite (TauCeti.LinearCode (ZMod 5) (OrbitPoint (ZMod 5) 3))
  have hinj : Function.Injective (evalReduced (ZMod 5) 3) :=
    evalReduced_injective (by decide) (by decide)
  rw [← higherWeightCount_reducedSymmCode_f5_one_six, CodingTheory.higherWeightCount_def,
    Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
  refine Finset.card_bij (fun W _ ↦ W.map (evalReduced (ZMod 5) 3)) ?_ ?_ ?_
  · intro W hW
    rw [Set.mem_toFinset, Set.mem_ofPred_eq] at hW ⊢
    rcases hW with ⟨hdim, hzeros⟩
    have hle : W.map (evalReduced (ZMod 5) 3) ≤ reducedSymmCode (ZMod 5) 3 := by
      rw [reducedSymmCode_def, ← Submodule.map_top]
      exact Submodule.map_mono le_top
    have hdimD : Module.finrank (ZMod 5) (W.map (evalReduced (ZMod 5) 3)) = 1 := by
      rw [← (Submodule.equivMapOfInjective (evalReduced (ZMod 5) 3) hinj W).finrank_eq, hdim]
    have hsupp := ncard_subcodeSupport_map_evalReduced W
    have hchoose : (Fintype.card (ZMod 5)).choose 3 = 10 := rfl
    rw [hzeros, hchoose] at hsupp
    exact ⟨hle, hdimD, hsupp⟩
  · intro W₁ _ W₂ _ hEq
    exact (Submodule.comap_map_eq_of_injective hinj W₁).symm.trans
      ((congrArg (Submodule.comap (evalReduced (ZMod 5) 3)) hEq).trans
        (Submodule.comap_map_eq_of_injective hinj W₂))
  · intro D hD
    rw [Set.mem_toFinset, Set.mem_ofPred_eq] at hD
    rcases hD with ⟨hDC, hdimD, hsupp⟩
    let W : Submodule (ZMod 5) (sigmaSubspace (ZMod 5) 3) := D.comap (evalReduced (ZMod 5) 3)
    have hmap : W.map (evalReduced (ZMod 5) 3) = D := by
      rw [Submodule.map_comap_eq, inf_eq_right]
      exact hDC
    have hWdim : Module.finrank (ZMod 5) W = 1 := by
      rw [(Submodule.equivMapOfInjective (evalReduced (ZMod 5) 3) hinj W).finrank_eq, hmap, hdimD]
    have hsub := ncard_subcodeSupport_map_evalReduced W
    have hchoose : (Fintype.card (ZMod 5)).choose 3 = 10 := rfl
    have hcard10 : Fintype.card (OrbitPoint (ZMod 5) 3) = 10 := by
      rw [card_orbitPoint]
      rfl
    have hle : ({Q : OrbitPoint (ZMod 5) 3 |
        ∀ f ∈ W, evalReduced (ZMod 5) 3 f Q = 0} : Set (OrbitPoint (ZMod 5) 3)).ncard ≤ 10 := by
      calc ({Q : OrbitPoint (ZMod 5) 3 |
          ∀ f ∈ W, evalReduced (ZMod 5) 3 f Q = 0} : Set (OrbitPoint (ZMod 5) 3)).ncard
        _ ≤ (Set.univ : Set (OrbitPoint (ZMod 5) 3)).ncard :=
            Set.ncard_le_ncard (Set.subset_univ _)
        _ = 10 := by rw [Set.ncard_univ, Nat.card_eq_fintype_card, hcard10]
    rw [hmap, hsupp, hchoose] at hsub
    exact ⟨W, Set.mem_toFinset.mpr ⟨hWdim, by omega⟩, hmap⟩

private noncomputable def f5ReindexEquiv :
    (OrbitPoint (ZMod 5) 3 → ZMod 5) ≃ₗ[ZMod 5] (Fin 10 → ZMod 5) where
  toFun x j := x (f5OrbitEquiv j)
  invFun y Q := y (f5OrbitEquiv.symm Q)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := funext fun Q ↦ by simp
  right_inv y := funext fun j ↦ by dsimp only; rw [Equiv.symm_apply_apply]

private theorem f5Reindex_eq_map :
    TauCeti.reindex (reducedSymmCode (ZMod 5) 3) f5OrbitEquiv =
      (reducedSymmCode (ZMod 5) 3).map f5ReindexEquiv.toLinearMap := by
  ext y
  rw [TauCeti.mem_reindex, Submodule.mem_map]
  constructor
  · rintro ⟨x, hx, hxy⟩
    exact ⟨x, hx, funext fun j ↦ hxy j⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, fun _ ↦ rfl⟩

private theorem subcodeSupport_map_f5Reindex
    (D : TauCeti.LinearCode (ZMod 5) (OrbitPoint (ZMod 5) 3)) :
    TauCeti.subcodeSupport (D.map f5ReindexEquiv.toLinearMap) =
      f5OrbitEquiv.symm '' TauCeti.subcodeSupport D := by
  ext j
  simp only [TauCeti.mem_subcodeSupport, Submodule.mem_map, Set.mem_image,
    LinearEquiv.coe_coe]
  constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, hcj⟩
    exact ⟨f5OrbitEquiv j, ⟨c, hc, hcj⟩, f5OrbitEquiv.symm_apply_apply j⟩
  · rintro ⟨Q, ⟨c, hc, hcQ⟩, rfl⟩
    refine ⟨f5ReindexEquiv c, ⟨c, hc, rfl⟩, ?_⟩
    simpa [f5ReindexEquiv, ← f5OrbitEquiv_apply] using hcQ

private theorem commonZeros_map_encodingEquiv_f5 (U : Submodule (ZMod 5) (Fin 4 → ZMod 5)) :
    let C' := TauCeti.reindex (reducedSymmCode (ZMod 5) 3) f5OrbitEquiv
    let e := isGeneratorMatrix_f5GeneratorMatrix.encodingEquiv
      linearIndependent_row_f5GeneratorMatrix
    {j : Fin 10 |
      ∀ c ∈ (U.map (e : (Fin 4 → ZMod 5) →ₗ[ZMod 5] C')).map C'.subtype, c j = 0} =
      {j : Fin 10 | f5GeneratorMatrix.col j ∈ Submodule.euclideanDual U} := by
  intro C' e
  ext j
  simp only [Set.mem_ofPred_eq, Submodule.mem_euclideanDual, Submodule.mem_map,
    Submodule.coe_subtype, LinearEquiv.coe_coe]
  constructor
  · intro h u hu
    have hmem : ((e u : C') : Fin 10 → ZMod 5) ∈
        (U.map (e : (Fin 4 → ZMod 5) →ₗ[ZMod 5] C')).map C'.subtype :=
      ⟨e u, ⟨u, hu, rfl⟩, rfl⟩
    have hz := h _ hmem
    rw [isGeneratorMatrix_f5GeneratorMatrix.coe_encodingEquiv_apply
      linearIndependent_row_f5GeneratorMatrix u] at hz
    exact hz
  · rintro h c ⟨y, ⟨u, hu, rfl⟩, rfl⟩
    rw [isGeneratorMatrix_f5GeneratorMatrix.coe_encodingEquiv_apply
      linearIndependent_row_f5GeneratorMatrix u]
    exact h u hu

private theorem compl_subcodeSupport {R ι : Type*} [Semiring R] (D : TauCeti.LinearCode R ι) :
    (TauCeti.subcodeSupport D)ᶜ = {j : ι | ∀ c ∈ D, c j = 0} := by
  ext j
  simp [TauCeti.mem_subcodeSupport]

private theorem ncard_subcodeSupport_add_ncard_commonZeros {R ι : Type*} [Semiring R] [Fintype ι]
    (D : TauCeti.LinearCode R ι) :
    (TauCeti.subcodeSupport D).ncard + ({j : ι | ∀ c ∈ D, c j = 0} : Set ι).ncard =
      Fintype.card ι := by
  rw [← compl_subcodeSupport, Set.ncard_add_ncard_compl, Nat.card_eq_fintype_card]

/-- In the column space $\mathbb{F}_5^4$ of `f5GeneratorMatrix`, there are exactly
$\binom{5}{2} = 10$ hyperplanes containing exactly $4$ of the $10$ columns. -/
theorem card_fourColHyperplanes_f5GeneratorMatrix :
    Set.ncard
      {S : Submodule (ZMod 5) (Fin 4 → ZMod 5) |
        Module.finrank (ZMod 5) S = 3 ∧
        (@Finset.filter (Fin 10) (fun j : Fin 10 ↦ f5GeneratorMatrix.col j ∈ S)
          (Classical.decPred _) Finset.univ).card = 4} =
      (5 : ℕ).choose 2 := by
  classical
  let C' := TauCeti.reindex (reducedSymmCode (ZMod 5) 3) f5OrbitEquiv
  let e := isGeneratorMatrix_f5GeneratorMatrix.encodingEquiv linearIndependent_row_f5GeneratorMatrix
  let _ : Finite (Submodule (ZMod 5) (Fin 4 → ZMod 5)) :=
    Finite.of_injective SetLike.coe SetLike.coe_injective
  let _ : Finite (TauCeti.LinearCode (ZMod 5) (Fin 10)) :=
    Finite.of_injective SetLike.coe SetLike.coe_injective
  let _ : Finite (TauCeti.LinearCode (ZMod 5) (OrbitPoint (ZMod 5) 3)) :=
    Finite.of_injective SetLike.coe SetLike.coe_injective
  let _ := Fintype.ofFinite (Submodule (ZMod 5) (Fin 4 → ZMod 5))
  let _ := Fintype.ofFinite (TauCeti.LinearCode (ZMod 5) (Fin 10))
  let _ := Fintype.ofFinite (TauCeti.LinearCode (ZMod 5) (OrbitPoint (ZMod 5) 3))
  have hC' : C' = (reducedSymmCode (ZMod 5) 3).map f5ReindexEquiv.toLinearMap := f5Reindex_eq_map
  have hfin_eq :
      (Finset.univ.filter fun D : TauCeti.LinearCode (ZMod 5) (Fin 10) ↦
        D ≤ C' ∧ Module.finrank (ZMod 5) D = 1 ∧ (TauCeti.subcodeSupport D).ncard = 6).card =
      (5 : ℕ).choose 2 := by
    rw [← higherWeightCount_reducedSymmCode_f5_one_six, CodingTheory.higherWeightCount_def,
      Set.ncard_eq_toFinset_card']
    refine Finset.card_bij (fun D _ ↦ D.comap f5ReindexEquiv.toLinearMap) ?_ ?_ ?_
    · intro D hD
      rw [Finset.mem_filter_univ] at hD
      rw [Set.mem_toFinset, Set.mem_ofPred_eq]
      rcases hD with ⟨hDC', hdimD, hsuppD⟩
      have hmap : (D.comap f5ReindexEquiv.toLinearMap).map f5ReindexEquiv.toLinearMap = D := by
        rw [Submodule.map_comap_eq, LinearEquiv.range, top_inf_eq]
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        have hx' : f5ReindexEquiv x ∈ (reducedSymmCode (ZMod 5) 3).map f5ReindexEquiv.toLinearMap :=
          hC' ▸ hDC' hx
        rcases Submodule.mem_map.mp hx' with ⟨y, hy, hyx⟩
        rwa [← f5ReindexEquiv.injective hyx]
      · have he := LinearEquiv.finrank_map_eq f5ReindexEquiv (D.comap f5ReindexEquiv.toLinearMap)
        rw [hmap, hdimD] at he
        exact he.symm
      · have hs := subcodeSupport_map_f5Reindex (D.comap f5ReindexEquiv.toLinearMap)
        rw [hmap] at hs
        rw [hs, Set.ncard_image_of_injective _ f5OrbitEquiv.symm.injective] at hsuppD
        exact hsuppD
    · intro D₁ _ D₂ _ hEq
      have hm₁ : (D₁.comap f5ReindexEquiv.toLinearMap).map f5ReindexEquiv.toLinearMap = D₁ := by
        rw [Submodule.map_comap_eq, LinearEquiv.range, top_inf_eq]
      have hm₂ : (D₂.comap f5ReindexEquiv.toLinearMap).map f5ReindexEquiv.toLinearMap = D₂ := by
        rw [Submodule.map_comap_eq, LinearEquiv.range, top_inf_eq]
      exact hm₁.symm.trans ((congrArg (Submodule.map f5ReindexEquiv.toLinearMap) hEq).trans hm₂)
    · intro D₀ hD₀
      rw [Set.mem_toFinset, Set.mem_ofPred_eq] at hD₀
      rcases hD₀ with ⟨hD₀C, hdim₀, hsupp₀⟩
      refine ⟨D₀.map f5ReindexEquiv.toLinearMap,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩,
        Submodule.comap_map_eq_of_injective f5ReindexEquiv.injective D₀⟩
      · exact hC' ▸ Submodule.map_mono hD₀C
      · exact (LinearEquiv.finrank_map_eq f5ReindexEquiv D₀).trans hdim₀
      · rw [subcodeSupport_map_f5Reindex,
          Set.ncard_image_of_injective _ f5OrbitEquiv.symm.injective, hsupp₀]
  rw [← hfin_eq, Set.ncard_eq_toFinset_card']
  refine Finset.card_bij
    (fun S _ ↦ ((Submodule.euclideanDual S).map (e : (Fin 4 → ZMod 5) →ₗ[ZMod 5] C')).map
      C'.subtype)
    ?_ ?_ ?_
  · intro S hS
    rw [Set.mem_toFinset, Set.mem_ofPred_eq] at hS
    rw [Finset.mem_filter_univ]
    rcases hS with ⟨hdimS, hevalS⟩
    let D : TauCeti.LinearCode (ZMod 5) (Fin 10) :=
      ((Submodule.euclideanDual S).map (e : (Fin 4 → ZMod 5) →ₗ[ZMod 5] C')).map C'.subtype
    have hdual_S := Submodule.finrank_add_finrank_euclideanDual S
    rw [Fintype.card_fin] at hdual_S
    have hdimD : Module.finrank (ZMod 5) D = 1 := by
      rw [Submodule.finrank_map_subtype_eq, LinearEquiv.finrank_map_eq]
      omega
    have hzeros : {j : Fin 10 | ∀ c ∈ D, c j = 0} = {j : Fin 10 | f5GeneratorMatrix.col j ∈ S} := by
      have h := commonZeros_map_encodingEquiv_f5 (Submodule.euclideanDual S)
      rwa [Submodule.euclideanDual_euclideanDual] at h
    have hset : ({j : Fin 10 | f5GeneratorMatrix.col j ∈ S} : Set (Fin 10)) =
        ((@Finset.filter (Fin 10) (fun j : Fin 10 ↦ f5GeneratorMatrix.col j ∈ S)
          (Classical.decPred _) Finset.univ : Finset (Fin 10)) : Set (Fin 10)) := by
      ext j
      simp
    have heval_ncard :
        ({j : Fin 10 | f5GeneratorMatrix.col j ∈ S} : Set (Fin 10)).ncard = 4 := by
      rw [hset, Set.ncard_coe_finset]
      simpa using hevalS
    have hsum := ncard_subcodeSupport_add_ncard_commonZeros D
    rw [Fintype.card_fin, hzeros, heval_ncard] at hsum
    have hD6 : (TauCeti.subcodeSupport D).ncard = 6 := by omega
    exact ⟨Submodule.map_subtype_le C' _, hdimD, hD6⟩
  · intro S₁ _ S₂ _ hEq
    have h1 : ((((Submodule.euclideanDual S₁).map
        (e : (Fin 4 → ZMod 5) →ₗ[ZMod 5] C')).map C'.subtype).comap C'.subtype).map
        (e.symm : C' →ₗ[ZMod 5] (Fin 4 → ZMod 5)) = Submodule.euclideanDual S₁ := by
      rw [Submodule.comap_map_eq_of_injective C'.injective_subtype]
      ext u
      simp only [Submodule.mem_map, LinearEquiv.coe_coe]
      exact ⟨fun ⟨y, ⟨v, hv, hvy⟩, hyu⟩ ↦ by subst hyu; simpa [← hvy] using hv,
        fun hu ↦ ⟨e u, ⟨u, hu, rfl⟩, e.symm_apply_apply u⟩⟩
    have h2 : ((((Submodule.euclideanDual S₂).map
        (e : (Fin 4 → ZMod 5) →ₗ[ZMod 5] C')).map C'.subtype).comap C'.subtype).map
        (e.symm : C' →ₗ[ZMod 5] (Fin 4 → ZMod 5)) = Submodule.euclideanDual S₂ := by
      rw [Submodule.comap_map_eq_of_injective C'.injective_subtype]
      ext u
      simp only [Submodule.mem_map, LinearEquiv.coe_coe]
      exact ⟨fun ⟨y, ⟨v, hv, hvy⟩, hyu⟩ ↦ by subst hyu; simpa [← hvy] using hv,
        fun hu ↦ ⟨e u, ⟨u, hu, rfl⟩, e.symm_apply_apply u⟩⟩
    have hdualEq : Submodule.euclideanDual S₁ = Submodule.euclideanDual S₂ :=
      h1.symm.trans ((congrArg (fun D : TauCeti.LinearCode (ZMod 5) (Fin 10) ↦
        (D.comap C'.subtype).map (e.symm : C' →ₗ[ZMod 5] (Fin 4 → ZMod 5))) hEq).trans h2)
    have hS1 := congrArg Submodule.euclideanDual hdualEq
    simpa [Submodule.euclideanDual_euclideanDual] using hS1
  · intro D hD
    rw [Finset.mem_filter_univ] at hD
    rcases hD with ⟨hDC', hdimD, hsuppD⟩
    let D₀ : Submodule (ZMod 5) C' := D.comap C'.subtype
    let U : Submodule (ZMod 5) (Fin 4 → ZMod 5) :=
      D₀.map (e.symm : C' →ₗ[ZMod 5] (Fin 4 → ZMod 5))
    let S : Submodule (ZMod 5) (Fin 4 → ZMod 5) := Submodule.euclideanDual U
    have hD₀_map : D₀.map C'.subtype = D := by
      rw [Submodule.map_comap_subtype, inf_of_le_right hDC']
    have hU_map : U.map (e : (Fin 4 → ZMod 5) →ₗ[ZMod 5] C') = D₀ := by
      ext x
      simp only [U, Submodule.mem_map, LinearEquiv.coe_coe]
      exact ⟨fun ⟨y, ⟨u, hu, hu_eq⟩, hy_eq⟩ ↦ by subst hy_eq; simpa [← hu_eq] using hu,
        fun hx ↦ ⟨e.symm x, ⟨x, hx, rfl⟩, e.apply_symm_apply x⟩⟩
    have hD_eq : (U.map (e : (Fin 4 → ZMod 5) →ₗ[ZMod 5] C')).map C'.subtype = D := by
      rw [hU_map, hD₀_map]
    have hdimU : Module.finrank (ZMod 5) U = 1 := by
      have h1 : Module.finrank (ZMod 5) (U.map (e : (Fin 4 → ZMod 5) →ₗ[ZMod 5] C')) =
          Module.finrank (ZMod 5) U := LinearEquiv.finrank_map_eq e U
      have h2 : Module.finrank (ZMod 5) D₀ = Module.finrank (ZMod 5) D := by
        rw [← Submodule.finrank_map_subtype_eq C' D₀, hD₀_map]
      rw [hU_map, h2, hdimD] at h1
      exact h1.symm
    have hdual_U := Submodule.finrank_add_finrank_euclideanDual U
    rw [Fintype.card_fin] at hdual_U
    have hdimS : Module.finrank (ZMod 5) S = 3 := by
      change Module.finrank (ZMod 5) (Submodule.euclideanDual U) = 3
      omega
    have hevalS :
        (@Finset.filter (Fin 10) (fun j : Fin 10 ↦ f5GeneratorMatrix.col j ∈ S)
          (Classical.decPred _) Finset.univ).card = 4 := by
      have hzeros : {j : Fin 10 | ∀ c ∈ D, c j = 0} =
          {j : Fin 10 | f5GeneratorMatrix.col j ∈ S} := by
        rw [← hD_eq]
        exact commonZeros_map_encodingEquiv_f5 U
      have hsum := ncard_subcodeSupport_add_ncard_commonZeros D
      rw [Fintype.card_fin, hsuppD, hzeros] at hsum
      have hncard4 : ({j : Fin 10 | f5GeneratorMatrix.col j ∈ S} : Set (Fin 10)).ncard = 4 := by
        omega
      have hset : ({j : Fin 10 | f5GeneratorMatrix.col j ∈ S} : Set (Fin 10)) =
          ((@Finset.filter (Fin 10) (fun j : Fin 10 ↦ f5GeneratorMatrix.col j ∈ S)
            (Classical.decPred _) Finset.univ : Finset (Fin 10)) : Set (Fin 10)) := by
        ext j
        simp
      rw [hset, Set.ncard_coe_finset] at hncard4
      exact hncard4
    refine ⟨S, Set.mem_toFinset.mpr ⟨hdimS, hevalS⟩, ?_⟩
    change ((Submodule.euclideanDual (Submodule.euclideanDual U)).map
      (e : (Fin 4 → ZMod 5) →ₗ[ZMod 5] C')).map C'.subtype = D
    rw [Submodule.euclideanDual_euclideanDual, hD_eq]

/-- Equivalently, in terms of `TauCeti.multisetOfCols f5GeneratorMatrix`, there are exactly
$\binom{5}{2} = 10$ planes in $\mathbb{P}^3(\mathbb{F}_5)$ containing exactly $4$ of the $10$
columns. -/
theorem card_fourPointHyperplanes_f5GeneratorMatrix :
    ∃ _ : Fintype (Projectivization (ZMod 5) (Fin 4 → ZMod 5)),
      Set.ncard
        {S : Submodule (ZMod 5) (Fin 4 → ZMod 5) |
          Module.finrank (ZMod 5) S = 3 ∧
          (TauCeti.multisetOfCols f5GeneratorMatrix).evalSubspace S = 4} =
        (5 : ℕ).choose 2 := by
  let _ : Fintype (Projectivization (ZMod 5) (Fin 4 → ZMod 5)) := Fintype.ofFinite _
  refine ⟨inferInstance, ?_⟩
  rw [← card_fourColHyperplanes_f5GeneratorMatrix]
  congr 1
  ext S
  simp only [Set.mem_ofPred_eq, and_congr_right_iff]
  intro _
  classical
  rw [CodingTheory.evalSubspace_multisetOfCols f5GeneratorMatrix col_ne_zero_f5GeneratorMatrix S]
  have hfilt :
      (Finset.univ.filter fun j : Fin 10 ↦
        (Projectivization.mk (ZMod 5) (f5GeneratorMatrix.col j)
          (col_ne_zero_f5GeneratorMatrix j)).submodule ≤ S) =
        @Finset.filter (Fin 10) (fun j : Fin 10 ↦ f5GeneratorMatrix.col j ∈ S)
          (Classical.decPred _) Finset.univ := by
    ext j
    simp [Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]
  rw [hfilt]

private theorem existsUnique_subminPlane_coeff_f5 :
    ∀ i j : ZMod 5, i ≠ j →
      ∃ g : ZMod 5, (g ≠ 0 ∧
        f5ZeroCount (fun k : Fin 4 ↦ (-i) ^ (3 - k.val) + g * (-j) ^ (3 - k.val)) = 4) ∧
        ∀ g' : ZMod 5, (g' ≠ 0 ∧
          f5ZeroCount (fun k : Fin 4 ↦ (-i) ^ (3 - k.val) + g' * (-j) ^ (3 - k.val)) = 4) →
          g' = g := by
  decide

/-- For each unordered pair of distinct factored Type I polynomials
$W_i = \prod_{k=1}^3 (x_k - i)$ and $W_j = \prod_{k=1}^3 (x_k - j)$ ($i \neq j$ in
$\mathbb{F}_5$), there is a unique nonzero scalar $g \in \mathbb{F}_5^\times$ such that
$W_i + g W_j$ vanishes on exactly $4$ of the $10$ orbit points of
$\mathbb{A}_D(\mathbb{F}_5)^3$. -/
theorem existsUnique_subminPlane_of_pair_f5 {i j : ZMod 5} (hij : i ≠ j) :
    ∃! g : ZMod 5, g ≠ 0 ∧
      (Finset.univ.filter (fun Q : OrbitPoint (ZMod 5) 3 ↦
        evalReduced (ZMod 5) 3
          ⟨factoredTypeIPoly 1 i 3 + g • factoredTypeIPoly 1 j 3,
            (sigmaSubspace (ZMod 5) 3).add_mem (factoredTypeIPoly_mem_sigmaSubspace 1 i 3)
              ((sigmaSubspace (ZMod 5) 3).smul_mem g
                (factoredTypeIPoly_mem_sigmaSubspace 1 j 3))⟩ Q = 0)).card = 4 := by
  have hconv : ∀ g : ZMod 5,
      (⟨factoredTypeIPoly 1 i 3 + g • factoredTypeIPoly 1 j 3,
        (sigmaSubspace (ZMod 5) 3).add_mem (factoredTypeIPoly_mem_sigmaSubspace 1 i 3)
          ((sigmaSubspace (ZMod 5) 3).smul_mem g
            (factoredTypeIPoly_mem_sigmaSubspace 1 j 3))⟩ : sigmaSubspace (ZMod 5) 3) =
        ⟨sigmaPoly (fun k : Fin 4 ↦ (-i) ^ (3 - k.val) + g * (-j) ^ (3 - k.val)),
          sigmaPoly_mem_sigmaSubspace _⟩ := fun g ↦ by
    apply Subtype.ext
    dsimp only
    rw [factoredTypeIPoly_eq_sigmaPoly 1 i 3, factoredTypeIPoly_eq_sigmaPoly 1 j 3]
    simp only [one_mul, ← sigmaPoly_smul, ← sigmaPoly_add]
    rfl
  simp_rw [hconv, card_orbitZeros_sigmaPoly_eq_f5ZeroCount]
  exact existsUnique_subminPlane_coeff_f5 i j hij

end Papers.arxiv_2201_01930
