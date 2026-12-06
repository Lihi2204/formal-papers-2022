module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Hyeok Kye, "Choi matrices revisited",
   arXiv:2206.09324 (v1), https://arxiv.org/abs/2206.09324, DOI:
   https://doi.org/10.1063/5.0107646. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_09324.MainTheorems

import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Counterexamples and Non-Abelian $M_2(\mathbb{C})$ Witnesses

Hypothesis-sharpness counterexamples for Theorem 2 `(iv)` and non-abelian $M_2(\mathbb{C})$ joint
non-vacuity and singularity witnesses for `arXiv:2206.09324v1` (*Choi matrices revisited*,
S.-H. Kye):
1. Explicit counterexamples on $M_1(\mathbb{C})$ and $M_2(\mathbb{C})$ demonstrating that
   $M_{\mathcal{B}} = \mathrm{Ad}_1$ does not force $b_{ij} = |\zeta_i\rangle\langle\zeta_j|$
   (via negation, basis-unit permutation, and $(3/5, 4/5)$ orthogonal rotation producing an
   invertible rank-$2$ basis element), and that complete positivity of $C_{\mathcal{B}}$ alone does
   not force the Choi correspondence.
2. Joint non-vacuity and singularity witnesses on non-abelian $M_2(\mathbb{C})$ built from the
   non-unitary upper-triangular matrix $\begin{pmatrix} 1 & 1 \\ 0 & 2 \end{pmatrix}$ and the
   rank-$1$ matrix unit $E_{00}$.

## Main declarations

- `Papers.arxiv_2206_09324.exists_basis_fin1_paulsenShultzM_eq_adMap_not_ketBra`,
  `Papers.arxiv_2206_09324.exists_basis_fin2_paulsenShultzM_eq_adMap_not_ketBra`,
  `Papers.arxiv_2206_09324.not_forall_paulsenShultz_basis_ketBra_fin2`,
  `Papers.arxiv_2206_09324.not_forall_paulsenShultz_basis_tfae_fin2`,
  `Papers.arxiv_2206_09324.exists_basis_fin2_paulsenShultzM_eq_adMap_isUnit_entry`,
  `Papers.arxiv_2206_09324.exists_basis_fin2_isCompletelyPositive_paulsenShultzC_not_ketBra`:
  counterexamples for the pointwise ket-bra basis condition and non-redundancy of the repaired
  hypotheses.
- `Papers.arxiv_2206_09324.upperTriangularWitness`,
  `Papers.arxiv_2206_09324.upperTriangularWitness_def`,
  `Papers.arxiv_2206_09324.upperTriangularWitness_apply`,
  `Papers.arxiv_2206_09324.isUnit_upperTriangularWitness`,
  `Papers.arxiv_2206_09324.upperTriangularWitness_mul_stdBasis_ne_comm`,
  `Papers.arxiv_2206_09324.star_upperTriangularWitness_mul_self_ne_one`,
  `Papers.arxiv_2206_09324.choi_correspondence_nonvacuity_fin2`,
  `Papers.arxiv_2206_09324.not_satisfiesChoiCorrespondence_adMap_stdBasis_fin2`: non-abelian
  $M_2(\mathbb{C})$ joint non-vacuity and singularity witnesses.

## Source correspondence

Cites `main.tex` (`arXiv:2206.09324v1`, Theorem 2 `(iv)`, lines 322–342).
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder Matrix
open CStarMatrix

namespace Papers.arxiv_2206_09324

/-! ### 1. Counterexamples to the unguarded ket-bra basis implication -/

section Counterexamples

private lemma det_ketBra_fin2 (u v : Fin 2 → ℂ) :
    (ofMatrix.symm (ketBra u v)).det = 0 := by
  rw [Matrix.det_fin_two]
  simp only [ofMatrix_symm_apply, ketBra_apply]
  ring

private lemma isCompletelyPositive_sum {ι n m : Type*} [Fintype n] [Fintype m]
    (s : Finset ι) (f : ι → (CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ))
    (hf : ∀ i ∈ s, IsCompletelyPositive (f i)) :
    IsCompletelyPositive (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isCompletelyPositive_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Scalar counterexample on $M_1(\mathbb{C})$: the negated unit basis $B_{(0,0)} = -E_{00}$
satisfies the Paulsen–Shultz Choi correspondence and $M_{\mathcal{B}} = \mathrm{Ad}_1$, yet admits
no basis $\zeta$ of $\mathbb{C}^1$ with $B_{(i,j)} = |\zeta_i\rangle\langle\zeta_j|$. -/
theorem exists_basis_fin1_paulsenShultzM_eq_adMap_not_ketBra :
    ∃ B : Module.Basis (Fin 1 × Fin 1) ℂ (CStarMatrix (Fin 1) (Fin 1) ℂ),
      (∀ (m : ℕ) [NeZero m]
          (φ : CStarMatrix (Fin 1) (Fin 1) ℂ →ₗ[ℂ] CStarMatrix (Fin m) (Fin m) ℂ),
        IsCompletelyPositive φ ↔ 0 ≤ basisChoi B φ) ∧
      paulsenShultzM B = adMap 1 ∧
      ¬ ∃ ζ : Module.Basis (Fin 1) ℂ (Fin 1 → ℂ),
          ∀ i j : Fin 1, B (i, j) = ketBra (ζ i) (ζ j) := by
  let B : Module.Basis (Fin 1 × Fin 1) ℂ (CStarMatrix (Fin 1) (Fin 1) ℂ) :=
    (stdUnitsBasis (Fin 1)).map (LinearEquiv.neg ℂ)
  have hB_apply (p : Fin 1 × Fin 1) : B p = -stdBasis p.1 p.2 := by
    rw [Module.Basis.map_apply, LinearEquiv.neg_apply, stdUnitsBasis_apply]
  have hM : paulsenShultzM B = adMap 1 := by
    refine (stdUnitsBasis (Fin 1)).ext fun ⟨i, j⟩ ↦ ?_
    rw [stdUnitsBasis_apply, paulsenShultzM_stdBasis, adMap_one, LinearMap.id_apply,
      Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_one, hB_apply]
    have hi : i = 0 := Subsingleton.elim i 0
    have hj : j = 0 := Subsingleton.elim j 0
    subst hi hj
    ext a b
    have ha : a = 0 := Subsingleton.elim a 0
    have hb : b = 0 := Subsingleton.elim b 0
    subst ha hb
    simp
  have h2 : ∃ s : CStarMatrix (Fin 1) (Fin 1) ℂ, IsUnit s ∧ paulsenShultzM B = adMap s :=
    ⟨1, isUnit_one, hM⟩
  refine ⟨B, ((paulsenShultz_basis_tfae B).out 2 1).mp h2, hM, ?_⟩
  rintro ⟨ζ, hζ⟩
  have hentry := congrArg (fun M : CStarMatrix (Fin 1) (Fin 1) ℂ ↦ (M 0 0).re) (hζ 0 0)
  rw [hB_apply (0, 0), CStarMatrix.neg_apply, stdBasis_apply, ketBra_apply, Complex.star_def,
    Complex.mul_conj, Complex.ofReal_re] at hentry
  simp only [and_self, ↓reduceIte, Complex.neg_re, Complex.one_re] at hentry
  linarith [Complex.normSq_nonneg (ζ 0 0)]

/-- Non-abelian permutation counterexample on $M_2(\mathbb{C})$: swapping the $(0, 0)$ and $(0, 1)$
standard matrix units yields a $\mathbb{C}$-basis $\mathcal{B}$ of $M_2(\mathbb{C})$ satisfying the
Paulsen–Shultz Choi correspondence and $M_{\mathcal{B}} = \mathrm{Ad}_1$, while $B_{(0, 0)} =
E_{01}$ is not self-adjoint and hence not of the form $|\zeta_0\rangle\langle\zeta_0|$. -/
theorem exists_basis_fin2_paulsenShultzM_eq_adMap_not_ketBra :
    ∃ B : Module.Basis (Fin 2 × Fin 2) ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ),
      (∀ (m : ℕ) [NeZero m]
          (φ : CStarMatrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] CStarMatrix (Fin m) (Fin m) ℂ),
        IsCompletelyPositive φ ↔ 0 ≤ basisChoi B φ) ∧
      paulsenShultzM B = adMap 1 ∧
      ¬ ∃ ζ : Module.Basis (Fin 2) ℂ (Fin 2 → ℂ),
          ∀ i j : Fin 2, B (i, j) = ketBra (ζ i) (ζ j) := by
  let π : (Fin 2 × Fin 2) ≃ (Fin 2 × Fin 2) := Equiv.swap (0, 0) (0, 1)
  let B : Module.Basis (Fin 2 × Fin 2) ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ) :=
    (stdUnitsBasis (Fin 2)).reindex π
  have hBq (q : Fin 2 × Fin 2) : B q = stdBasis (π.symm q).1 (π.symm q).2 := by
    rw [Module.Basis.reindex_apply, stdUnitsBasis_apply]
  have hM : paulsenShultzM B = adMap 1 := by
    refine (stdUnitsBasis (Fin 2)).ext fun ⟨i, j⟩ ↦ ?_
    rw [stdUnitsBasis_apply, paulsenShultzM_stdBasis, adMap_one, LinearMap.id_apply]
    have hsum : (∑ q : Fin 2 × Fin 2, B q i j • B q) =
        ∑ q : Fin 2 × Fin 2,
          stdBasis (π.symm q).1 (π.symm q).2 i j • stdBasis (π.symm q).1 (π.symm q).2 :=
      Finset.sum_congr rfl fun q _ ↦ by rw [hBq q]
    rw [hsum]
    refine (Equiv.sum_comp π.symm
      (fun p : Fin 2 × Fin 2 ↦ stdBasis p.1 p.2 i j • stdBasis p.1 p.2)).trans ?_
    rw [Fintype.sum_eq_single (i, j) fun p hp ↦ ?_]
    · simp
    · have hne : ¬(p.1 = i ∧ p.2 = j) := fun ⟨h1, h2⟩ ↦ hp (Prod.ext h1 h2)
      simp [hne]
  have h2 : ∃ s : CStarMatrix (Fin 2) (Fin 2) ℂ, IsUnit s ∧ paulsenShultzM B = adMap s :=
    ⟨1, isUnit_one, hM⟩
  refine ⟨B, ((paulsenShultz_basis_tfae B).out 2 1).mp h2, hM, ?_⟩
  rintro ⟨ζ, hζ⟩
  have hB00 : B (0, 0) = stdBasis 0 1 := by
    rw [Module.Basis.reindex_apply]
    have hswap : π.symm (0, 0) = (0, 1) := by
      change Equiv.swap ((0 : Fin 2), (0 : Fin 2)) (0, 1) (0, 0) = (0, 1)
      exact Equiv.swap_apply_left (0, 0) (0, 1)
    rw [hswap, stdUnitsBasis_apply]
  have hsa : star (B (0, 0)) = B (0, 0) := by rw [hζ 0 0, star_ketBra]
  rw [hB00, star_stdBasis] at hsa
  have h01 := congrArg (fun M : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) hsa
  norm_num [stdBasis_apply] at h01

/-- Direct refutation on $M_2(\mathbb{C})$ of the unguarded implication from the Paulsen–Shultz
Choi correspondence to a pointwise ket-bra basis decomposition. -/
theorem not_forall_paulsenShultz_basis_ketBra_fin2 :
    ¬ ∀ B : Module.Basis (Fin 2 × Fin 2) ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ),
      (∀ (m : ℕ) [NeZero m]
          (φ : CStarMatrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] CStarMatrix (Fin m) (Fin m) ℂ),
        IsCompletelyPositive φ ↔ 0 ≤ basisChoi B φ) →
      ∃ ζ : Module.Basis (Fin 2) ℂ (Fin 2 → ℂ),
        ∀ i j : Fin 2, B (i, j) = ketBra (ζ i) (ζ j) := by
  intro hall
  obtain ⟨B, hchoi, _, hnot⟩ := exists_basis_fin2_paulsenShultzM_eq_adMap_not_ketBra
  exact hnot (hall B hchoi)

/-- Direct refutation on $M_2(\mathbb{C})$ of the full four-way equivalence claimed in Theorem 2
(`main.tex`, lines 329–342). -/
theorem not_forall_paulsenShultz_basis_tfae_fin2 :
    ¬ ∀ B : Module.Basis (Fin 2 × Fin 2) ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ),
      List.TFAE
        [ ∀ (m : ℕ) [NeZero m]
              (φ : CStarMatrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] CStarMatrix (Fin m) (Fin m) ℂ),
            IsCompletelyPositive φ ↔ 0 ≤ basisChoi B φ,
          ∃ s : CStarMatrix (Fin 2) (Fin 2) ℂ, IsUnit s ∧ paulsenShultzM B = adMap s,
          ∃ s : CStarMatrix (Fin 2) (Fin 2) ℂ, paulsenShultzM B = adMap s,
          ∃ ζ : Module.Basis (Fin 2) ℂ (Fin 2 → ℂ),
            ∀ i j : Fin 2, B (i, j) = ketBra (ζ i) (ζ j) ] := by
  intro hall
  exact not_forall_paulsenShultz_basis_ketBra_fin2 fun B hchoi ↦ ((hall B).out 1 4).mp hchoi

/-- Orthogonal-rotation counterexample on $M_2(\mathbb{C})$: rotating $E_{00}$ and $E_{11}$ by
$(3/5, 4/5)$ while fixing $E_{01}$ and $E_{10}$ yields a $\mathbb{C}$-basis $\mathcal{B}$ of
$M_2(\mathbb{C})$ satisfying the Paulsen–Shultz Choi correspondence and $M_{\mathcal{B}} =
\mathrm{Ad}_1$, while $B_{(0, 0)} = \frac{3}{5} E_{00} + \frac{4}{5} E_{11}$ is invertible of matrix
rank $2$ and hence cannot equal any rank-one ket-bra $|\zeta_0\rangle\langle\zeta_0|$. -/
theorem exists_basis_fin2_paulsenShultzM_eq_adMap_isUnit_entry :
    ∃ B : Module.Basis (Fin 2 × Fin 2) ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ),
      (∀ (m : ℕ) [NeZero m]
          (φ : CStarMatrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] CStarMatrix (Fin m) (Fin m) ℂ),
        IsCompletelyPositive φ ↔ 0 ≤ basisChoi B φ) ∧
      paulsenShultzM B = adMap 1 ∧
      IsUnit (B (0, 0)) ∧
      (ofMatrix.symm (B (0, 0))).rank = 2 ∧
      ¬ ∃ ζ : Module.Basis (Fin 2) ℂ (Fin 2 → ℂ),
          ∀ i j : Fin 2, B (i, j) = ketBra (ζ i) (ζ j) := by
  let F : (Fin 2 × Fin 2) → CStarMatrix (Fin 2) (Fin 2) ℂ := fun p ↦
    if p = (0, 0) then (3 / 5 : ℂ) • stdBasis 0 0 + (4 / 5 : ℂ) • stdBasis 1 1
    else if p = (1, 1) then (4 / 5 : ℂ) • stdBasis 0 0 - (3 / 5 : ℂ) • stdBasis 1 1
    else stdBasis p.1 p.2
  let R : CStarMatrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ :=
    (stdUnitsBasis (Fin 2)).constr ℂ F
  have hR_std (i j : Fin 2) : R (stdBasis i j) = F (i, j) := by
    have h : stdBasis i j = stdUnitsBasis (Fin 2) (i, j) := (stdUnitsBasis_apply (i, j)).symm
    rw [h, Module.Basis.constr_basis]
  have hF00 : F (0, 0) = (3 / 5 : ℂ) • stdBasis 0 0 + (4 / 5 : ℂ) • stdBasis 1 1 := rfl
  have hF01 : F (0, 1) = stdBasis 0 1 := rfl
  have hF10 : F (1, 0) = stdBasis 1 0 := rfl
  have hF11 : F (1, 1) = (4 / 5 : ℂ) • stdBasis 0 0 - (3 / 5 : ℂ) • stdBasis 1 1 := rfl
  have hRR : R.comp R = LinearMap.id := by
    refine (stdUnitsBasis (Fin 2)).ext fun p ↦ ?_
    rcases p with ⟨i, j⟩
    rw [stdUnitsBasis_apply, LinearMap.comp_apply, LinearMap.id_apply, hR_std]
    fin_cases i <;> fin_cases j
    · change R (F (0, 0)) = stdBasis 0 0
      rw [hF00, map_add, map_smul, map_smul, hR_std, hR_std, hF00, hF11]
      ext a b
      fin_cases a <;> fin_cases b <;>
        norm_num [CStarMatrix.add_apply, CStarMatrix.sub_apply, CStarMatrix.smul_apply,
          stdBasis_apply]
    · change R (F (0, 1)) = stdBasis 0 1
      rw [hF01, hR_std, hF01]
    · change R (F (1, 0)) = stdBasis 1 0
      rw [hF10, hR_std, hF10]
    · change R (F (1, 1)) = stdBasis 1 1
      rw [hF11, map_sub, map_smul, map_smul, hR_std, hR_std, hF00, hF11]
      ext a b
      fin_cases a <;> fin_cases b <;>
        norm_num [CStarMatrix.add_apply, CStarMatrix.sub_apply, CStarMatrix.smul_apply,
          stdBasis_apply]
  let eR : CStarMatrix (Fin 2) (Fin 2) ℂ ≃ₗ[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ :=
    LinearEquiv.ofLinearMap R R hRR hRR
  let B : Module.Basis (Fin 2 × Fin 2) ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ) :=
    (stdUnitsBasis (Fin 2)).map eR
  have hB_apply (i j : Fin 2) : B (i, j) = F (i, j) := by
    rw [Module.Basis.map_apply, stdUnitsBasis_apply]
    exact hR_std i j
  have hM : paulsenShultzM B = adMap 1 := by
    refine (stdUnitsBasis (Fin 2)).ext fun ⟨i, j⟩ ↦ ?_
    rw [stdUnitsBasis_apply, paulsenShultzM_stdBasis, adMap_one, LinearMap.id_apply,
      Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, hB_apply]
    ext a b
    fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
      norm_num [F, CStarMatrix.add_apply, CStarMatrix.sub_apply, CStarMatrix.smul_apply,
        stdBasis_apply]
  have h2 : ∃ s : CStarMatrix (Fin 2) (Fin 2) ℂ, IsUnit s ∧ paulsenShultzM B = adMap s :=
    ⟨1, isUnit_one, hM⟩
  have hdet_B00 : (ofMatrix.symm (B (0, 0))).det ≠ 0 := by
    rw [hB_apply 0 0, Matrix.det_fin_two]
    norm_num [F, CStarMatrix.add_apply, CStarMatrix.smul_apply, stdBasis_apply]
  have hunit_B00 : IsUnit (B (0, 0)) := (isUnit_iff_det_ne_zero _).mpr hdet_B00
  have hrank_B00 : (ofMatrix.symm (B (0, 0))).rank = 2 := by
    have hr := (tmulRank_tildeVec_eq_rank (B (0, 0))).symm.trans
      ((tmulRank_tildeVec_eq_card_iff_isUnit (B (0, 0))).mpr hunit_B00)
    simpa using hr
  refine ⟨B, ((paulsenShultz_basis_tfae B).out 2 1).mp h2, hM, hunit_B00, hrank_B00, ?_⟩
  rintro ⟨ζ, hζ⟩
  exact hdet_B00 (by rw [hζ 0 0, det_ketBra_fin2])

/-- Non-redundancy witness on $M_2(\mathbb{C})$ for
`paulsenShultz_basis_ketBra_tfae_of_isCompletelyPositive`: there exists a $\mathbb{C}$-basis
$\mathcal{B}$ of $M_2(\mathbb{C})$ such that $C_{\mathcal{B}}$ is completely positive, yet
$\mathcal{B}$ neither satisfies the Paulsen–Shultz Choi correspondence nor admits a pointwise
ket-bra basis decomposition. -/
theorem exists_basis_fin2_isCompletelyPositive_paulsenShultzC_not_ketBra :
    ∃ B : Module.Basis (Fin 2 × Fin 2) ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ),
      IsCompletelyPositive (paulsenShultzC B) ∧
      ¬ (∀ (m : ℕ) [NeZero m]
          (φ : CStarMatrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] CStarMatrix (Fin m) (Fin m) ℂ),
        IsCompletelyPositive φ ↔ 0 ≤ basisChoi B φ) ∧
      ¬ ∃ ζ : Module.Basis (Fin 2) ℂ (Fin 2 → ℂ),
          ∀ i j : Fin 2, B (i, j) = ketBra (ζ i) (ζ j) := by
  let Φ : CStarMatrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ :=
    LinearMap.id + ∑ p : Fin 2 × Fin 2, adMap (stdBasis p.1 p.2)
  have hcp_Φ : IsCompletelyPositive Φ :=
    isCompletelyPositive_id.add
      (isCompletelyPositive_sum Finset.univ _ fun p _ ↦ isCompletelyPositive_adMap _)
  have hΦ_eval (X : CStarMatrix (Fin 2) (Fin 2) ℂ) :
      Φ X = X + (X 0 0 + X 1 1) • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ) := by
    ext a b
    simp only [Φ, LinearMap.add_apply, LinearMap.id_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, adMap_apply, star_stdBasis, CStarMatrix.mul_apply, CStarMatrix.add_apply,
      CStarMatrix.smul_apply, CStarMatrix.one_apply, stdBasis_apply, smul_eq_mul]
    fin_cases a <;> fin_cases b <;> norm_num
  let trLin : CStarMatrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun Y ↦ Y 0 0 + Y 1 1
      map_add' := fun _ _ ↦ by simp only [CStarMatrix.add_apply]; ring
      map_smul' := fun _ _ ↦ by
        simp only [CStarMatrix.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  let Ψ : CStarMatrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ :=
    LinearMap.id - (1 / 3 : ℂ) • LinearMap.smulRight trLin 1
  have hΦΨ : Φ.comp Ψ = LinearMap.id := by
    ext Y a b
    rw [LinearMap.comp_apply, hΦ_eval, LinearMap.id_apply]
    simp only [Ψ, trLin, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply,
      LinearMap.smulRight_apply, LinearMap.coe_mk, AddHom.coe_mk, CStarMatrix.add_apply,
      CStarMatrix.sub_apply, CStarMatrix.smul_apply, CStarMatrix.one_apply, smul_eq_mul]
    fin_cases a <;> fin_cases b <;> norm_num <;> ring
  have hΨΦ : Ψ.comp Φ = LinearMap.id := by
    ext X a b
    rw [LinearMap.comp_apply, LinearMap.id_apply]
    simp only [Ψ, trLin, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply,
      LinearMap.smulRight_apply, LinearMap.coe_mk, AddHom.coe_mk, hΦ_eval, CStarMatrix.add_apply,
      CStarMatrix.sub_apply, CStarMatrix.smul_apply, CStarMatrix.one_apply, smul_eq_mul]
    fin_cases a <;> fin_cases b <;> norm_num <;> ring
  let eΦ : CStarMatrix (Fin 2) (Fin 2) ℂ ≃ₗ[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ :=
    LinearEquiv.ofLinearMap Φ Ψ hΦΨ hΨΦ
  let B : Module.Basis (Fin 2 × Fin 2) ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ) :=
    (stdUnitsBasis (Fin 2)).map eΦ
  have hC_eq : paulsenShultzC B = Φ := by
    refine (stdUnitsBasis (Fin 2)).ext fun ⟨i, j⟩ ↦ ?_
    rw [stdUnitsBasis_apply, paulsenShultzC_stdBasis, Module.Basis.map_apply, stdUnitsBasis_apply]
    rfl
  have hcp_B : IsCompletelyPositive (paulsenShultzC B) := hC_eq ▸ hcp_Φ
  have hdet_B00 : (ofMatrix.symm (B (0, 0))).det ≠ 0 := by
    have hB00 : B (0, 0) = Φ (stdBasis 0 0) := by
      rw [Module.Basis.map_apply, stdUnitsBasis_apply]
      rfl
    rw [hB00, hΦ_eval, Matrix.det_fin_two]
    norm_num [CStarMatrix.add_apply, CStarMatrix.smul_apply, CStarMatrix.one_apply, stdBasis_apply]
  have hnot_ket : ¬ ∃ ζ : Module.Basis (Fin 2) ℂ (Fin 2 → ℂ),
      ∀ i j : Fin 2, B (i, j) = ketBra (ζ i) (ζ j) := by
    rintro ⟨ζ, hζ⟩
    exact hdet_B00 (by rw [hζ 0 0, det_ketBra_fin2])
  have hnot_choi : ¬ (∀ (m : ℕ) [NeZero m]
      (φ : CStarMatrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] CStarMatrix (Fin m) (Fin m) ℂ),
      IsCompletelyPositive φ ↔ 0 ≤ basisChoi B φ) :=
    fun hchoi ↦ hnot_ket
      (((paulsenShultz_basis_ketBra_tfae_of_isCompletelyPositive B hcp_B).out 1 4).mp hchoi)
  exact ⟨B, hcp_B, hnot_choi, hnot_ket⟩

end Counterexamples

/-! ### 2. Intended-domain joint non-vacuity and singularity witnesses on $M_2(\mathbb{C})$ -/

section NonVacuityWitnesses

/-- Non-unitary upper-triangular invertible matrix
$\begin{pmatrix} 1 & 1 \\ 0 & 2 \end{pmatrix} \in M_2(\mathbb{C})$. -/
@[nolint defsWithUnderscore]
def upperTriangularWitness : CStarMatrix (Fin 2) (Fin 2) ℂ :=
  stdBasis 0 0 + stdBasis 0 1 + (2 : ℂ) • stdBasis 1 1

/-- Explicit matrix-unit expansion of `upperTriangularWitness`. -/
theorem upperTriangularWitness_def :
    upperTriangularWitness = stdBasis 0 0 + stdBasis 0 1 + (2 : ℂ) • stdBasis 1 1 := by rfl

@[simp, grind =] theorem upperTriangularWitness_apply (i j : Fin 2) :
    upperTriangularWitness i j = if i = 0 then 1 else if j = 1 then 2 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [upperTriangularWitness_def, CStarMatrix.add_apply, CStarMatrix.smul_apply,
      stdBasis_apply]

/-- The matrix `upperTriangularWitness` is invertible in $M_2(\mathbb{C})$. -/
theorem isUnit_upperTriangularWitness : IsUnit upperTriangularWitness := by
  rw [isUnit_iff_det_ne_zero, Matrix.det_fin_two]
  norm_num [upperTriangularWitness_apply]

/-- Non-commutativity witness: `upperTriangularWitness` does not commute with $E_{10}$ in
$M_2(\mathbb{C})$. -/
theorem upperTriangularWitness_mul_stdBasis_ne_comm :
    upperTriangularWitness * stdBasis 1 0 ≠ stdBasis 1 0 * upperTriangularWitness := by
  intro h
  have h00 := congrArg (fun M : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h
  norm_num [CStarMatrix.mul_apply, Fin.sum_univ_two, upperTriangularWitness_apply,
    stdBasis_apply] at h00

/-- Non-unitarity witness: `upperTriangularWitness` satisfies $s^* s \ne 1$ in
$M_2(\mathbb{C})$. -/
theorem star_upperTriangularWitness_mul_self_ne_one :
    star upperTriangularWitness * upperTriangularWitness ≠ 1 := by
  intro h
  have h11 := congrArg (fun M : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ M 1 1) h
  norm_num [CStarMatrix.mul_apply, CStarMatrix.star_apply, CStarMatrix.one_apply, Fin.sum_univ_two,
    upperTriangularWitness_apply] at h11

/-- Joint non-vacuity witness on non-abelian $M_2(\mathbb{C})$ for `choi_correspondence_tfae` and
`paulsenShultz_basis_ketBra_tfae_of_isCompletelyPositive` built from `upperTriangularWitness`:
establishes the Choi correspondence, complete order isomorphism property, flattened rank $1$, full
Schmidt rank $2$, and a non-standard ket-bra $\mathbb{C}$-basis $\mathcal{B}_0$ of $M_2(\mathbb{C})$
with completely positive $C_{\mathcal{B}_0}$ satisfying all Paulsen–Shultz conditions. -/
theorem choi_correspondence_nonvacuity_fin2 :
    SatisfiesChoiCorrespondence (choiMatrix (adMap upperTriangularWitness)) ∧
      IsCompleteOrderIso (adMap upperTriangularWitness) ∧
      (ofMatrix.symm
        (blockNonUnitalStarAlgEquiv (choiMatrix (adMap upperTriangularWitness)))).rank = 1 ∧
      TensorProduct.tmulRank ℂ (Fin 2 → ℂ) (Fin 2 → ℂ) (tildeVec upperTriangularWitness) = 2 ∧
      ∃ B₀ : Module.Basis (Fin 2 × Fin 2) ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ),
        B₀ ≠ stdUnitsBasis (Fin 2) ∧
        IsCompletelyPositive (paulsenShultzC B₀) ∧
        (∀ (m : ℕ) [NeZero m]
            (φ : CStarMatrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] CStarMatrix (Fin m) (Fin m) ℂ),
          IsCompletelyPositive φ ↔ 0 ≤ basisChoi B₀ φ) ∧
        (∃ t : CStarMatrix (Fin 2) (Fin 2) ℂ, IsUnit t ∧ paulsenShultzM B₀ = adMap t) ∧
        ∃ ζ : Module.Basis (Fin 2) ℂ (Fin 2 → ℂ),
          ∀ i j : Fin 2, B₀ (i, j) = ketBra (ζ i) (ζ j) := by
  have hs₀ : IsUnit upperTriangularWitness := isUnit_upperTriangularWitness
  have h5 : ∃ s : CStarMatrix (Fin 2) (Fin 2) ℂ,
      IsUnit s ∧ adMap upperTriangularWitness = adMap s := ⟨upperTriangularWitness, hs₀, rfl⟩
  have htfae1 := choiMatrix_correspondence_tfae (adMap upperTriangularWitness)
  have hchoi_S₀ : SatisfiesChoiCorrespondence (choiMatrix (adMap upperTriangularWitness)) :=
    (htfae1.out 5 1).mp h5
  have hcoi_σ₀ : IsCompleteOrderIso (adMap upperTriangularWitness) :=
    (htfae1.out 5 4).mp h5
  have h6 : 0 ≤ choiMatrix (adMap upperTriangularWitness) ∧
      (ofMatrix.symm
        (blockNonUnitalStarAlgEquiv (choiMatrix (adMap upperTriangularWitness)))).rank = 1 ∧
      ∀ Ψ ∈ LinearMap.range (bipartiteEnd (choiMatrix (adMap upperTriangularWitness))), Ψ ≠ 0 →
        TensorProduct.tmulRank ℂ (Fin 2 → ℂ) (Fin 2 → ℂ) Ψ = Fintype.card (Fin 2) :=
    (htfae1.out 5 6).mp h5
  have hrank_S₀ : (ofMatrix.symm
      (blockNonUnitalStarAlgEquiv (choiMatrix (adMap upperTriangularWitness)))).rank = 1 :=
    h6.2.1
  have hschmidt_s₀ :
      TensorProduct.tmulRank ℂ (Fin 2 → ℂ) (Fin 2 → ℂ) (tildeVec upperTriangularWitness) = 2 := by
    simpa using (tmulRank_tildeVec_eq_card_iff_isUnit upperTriangularWitness).mpr hs₀
  let u₀ : (CStarMatrix (Fin 2) (Fin 2) ℂ)ˣ := hs₀.unit
  let B₀ : Module.Basis (Fin 2 × Fin 2) ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ) :=
    (stdUnitsBasis (Fin 2)).map (adMapUnitEquiv u₀)
  have hC_B₀ : paulsenShultzC B₀ = adMap upperTriangularWitness := by
    refine (stdUnitsBasis (Fin 2)).ext fun ⟨i, j⟩ ↦ ?_
    rw [stdUnitsBasis_apply, paulsenShultzC_stdBasis, Module.Basis.map_apply,
      stdUnitsBasis_apply, adMapUnitEquiv_apply, IsUnit.unit_spec]
  have hne_std : B₀ ≠ stdUnitsBasis (Fin 2) := by
    intro heq
    have h00 := congrArg (fun (B : Module.Basis (Fin 2 × Fin 2) ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ)) ↦
      B (0, 0) 1 1) heq
    rw [Module.Basis.map_apply, stdUnitsBasis_apply, adMapUnitEquiv_apply, hs₀.unit_spec,
      adMap_apply] at h00
    norm_num [CStarMatrix.mul_apply, CStarMatrix.star_apply, Fin.sum_univ_two,
      upperTriangularWitness_apply, stdBasis_apply] at h00
  have hcp_B₀ : IsCompletelyPositive (paulsenShultzC B₀) :=
    hC_B₀ ▸ isCompletelyPositive_adMap upperTriangularWitness
  have hket_B₀ : ∃ ζ : Module.Basis (Fin 2) ℂ (Fin 2 → ℂ),
      ∀ i j : Fin 2, B₀ (i, j) = ketBra (ζ i) (ζ j) :=
    (exists_basis_ketBra_iff_isCompleteOrderIso_paulsenShultzC B₀).mpr (hC_B₀ ▸ hcoi_σ₀)
  have htfae2 := paulsenShultz_basis_ketBra_tfae_of_isCompletelyPositive B₀ hcp_B₀
  exact ⟨hchoi_S₀, hcoi_σ₀, hrank_S₀, hschmidt_s₀, B₀, hne_std, hcp_B₀,
    (htfae2.out 4 1).mp hket_B₀, (htfae2.out 4 2).mp hket_B₀, hket_B₀⟩

/-- Negative benchmark on $M_2(\mathbb{C})$: the Choi matrix of conjugation by the singular rank-one
matrix unit $E_{00}$ fails the Choi correspondence. -/
theorem not_satisfiesChoiCorrespondence_adMap_stdBasis_fin2 :
    ¬ SatisfiesChoiCorrespondence (choiMatrix (adMap (stdBasis (0 : Fin 2) 0))) := by
  rw [choiMatrix_adMap, satisfiesChoiCorrespondence_tildeVec_iff_isUnit, isUnit_iff_det_ne_zero,
    Matrix.det_fin_two]
  norm_num [stdBasis_apply]

end NonVacuityWitnesses

end Papers.arxiv_2206_09324
