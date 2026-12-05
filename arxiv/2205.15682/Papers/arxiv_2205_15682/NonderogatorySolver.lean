module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gilbert Groenewald, Dawie Janse van
   Rensburg, Andre Ran, Madelein van Straaten, Frieda Theron, "Solutions of the matrix equation
   $p(X)=A$, with polynomial function $p(\\lambda)$ over field extensions of $\\mathbb{Q}$",
   arXiv:2205.15682, https://arxiv.org/abs/2205.15682. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_15682.BlockToeplitzSolver

import Mathlib.Analysis.Complex.Basic

/-!
# Nonderogatory Solver, Main Theorems (1.1 & 7.1), and Post-Theorem Remarks

This module formalizes Theorem 1.1 (`\`), Theorem 7.1 (`\`),
and the post-Theorem 7.1 remarks of Groenewald, Janse van Rensburg, Ran, Theron, and van Straaten
(`arXiv:2205.15682`):

- **Theorem 7.1 (`thm_main`, parts (i)–(v), `\`)** and **Theorem 1.1
  (`thm_main_intro`, `\`)**: necessary and sufficient conditions, explicit
  block-Toeplitz construction, exact solution count `∏ j, m_j`, and infinite-solution regime for
  `p(X) = A` with nonderogatory `A`.
- Post-Theorem 7.1 remarks (`remark_derogatory_block_sufficient`,
  `remark_derogatory_non_block_example`) and the verified counterexample + sharp repair for the
  Section 7 "Remark on complex solutions" (`erratum_complex_solutions_counterexample`,
  `remark_complex_solutions_repaired`).

## Main declarations

- `thm_main_i`, `thm_main_ii`, `thm_main_iii`, `thm_main_iv_equiv`, `thm_main_iv_card`,
  `thm_main_v`, `thm_main_intro`: Theorem 7.1 (`\`) and Theorem 1.1
  (`\`).
- `remark_derogatory_block_sufficient`, `remark_derogatory_non_block_example`,
  `erratum_complex_solutions_counterexample`, `remark_complex_solutions_repaired`:
  post-Theorem 7.1 remarks and Section 7 complex-solutions erratum analysis.

## Source correspondence

- `main.tex`:
  - Section 1 (`\`, lines 86--92): `thm_main_intro`.
  - Section 7 (`\` and post-theorem remarks, lines 945--1001): all remaining
    declarations.

## Formalization Notes

- Section 7, "Remark on complex solutions" (`main.tex`, lines
  993--994, `arXiv:2205.15682`): `erratum_complex_solutions_counterexample` exhibits `A = J_2(0)`
  and `p(λ) = λ^4 + λ^2` over `ℚ` (where `ℍ = ℚ`, `X_ℂ = [[i, i/2], [0, i]]` solves
  `p(X_ℂ) = A`, yet no `ℚ`-solution exists); `remark_complex_solutions_repaired` proves the
  repaired statement when `A` is simple (`∀ j, d_j = 1`).
-/

@[expose] public section

namespace Papers.arxiv_2205_15682

open Matrix Polynomial
open scoped Kronecker

/-! ### Main Theorems: Theorem 7.1 (`thm_main`) and Theorem 1.1 (`thm_main_intro`) -/

section MainTheorems

/-- **Theorem 7.1(i) ((i), lines 946–947):**
Let `A : Matrix (Fin n) (Fin n) F` be nonderogatory over a field `F`, and suppose `aeval X p = A`
for some `X : Matrix (Fin n) (Fin n) F`. Then for every root `λ_j : AlgebraicClosure F` of the
characteristic polynomial of `A`, there exists `μ ∈ F(λ_j)` such that `p(μ) = λ_j`. -/
theorem thm_main_i {n : ℕ} {F : Type*} [Field F]
    {A X : Matrix (Fin n) (Fin n) F} (hA : IsNonderogatory A)
    {p : F[X]} (hX : aeval X p = A)
    {lam_j : AlgebraicClosure F}
    (hlam : (A.charpoly.map (algebraMap F (AlgebraicClosure F))).IsRoot lam_j) :
    ∃ μ : IntermediateField.adjoin F ({lam_j} : Set (AlgebraicClosure F)),
      p.eval₂ (algebraMap F (IntermediateField.adjoin F ({lam_j} : Set (AlgebraicClosure F)))) μ =
        ⟨lam_j, IntermediateField.mem_adjoin_simple_self F lam_j⟩ :=
  prop_Drazin_i hA hX hlam

/-- **Theorem 7.1(ii) ((ii), lines 948–950):**
For each irreducible factor `g_j` (`[Field F]`) with root `λ_j : AlgebraicClosure F`, Drazin's
construction yields a bijection between the fiber `{μ : F(λ_j) // p(μ) = λ_j}` and the companion
block solutions `{X_{1,j} // aeval X_{1,j} p = rowCompanion (g_j).natDegree (g_j)}`. In
particular, when the fiber is finite of cardinality `m_j`, there are precisely `m_j` solutions
`X_{1,j}`. -/
theorem thm_main_ii {F : Type*} [Field F] {g : F[X]} (hg : g.Monic) (hirr : Irreducible g)
    {lam_j : AlgebraicClosure F}
    (hroot : (g.map (algebraMap F (AlgebraicClosure F))).IsRoot lam_j)
    (p : F[X])
    [Fintype {μ : IntermediateField.adjoin F ({lam_j} : Set (AlgebraicClosure F)) //
      p.eval₂ (algebraMap F (IntermediateField.adjoin F ({lam_j} : Set (AlgebraicClosure F)))) μ =
        ⟨lam_j, IntermediateField.mem_adjoin_simple_self F lam_j⟩}]
    [Fintype {X₁ : Matrix (Fin g.natDegree) (Fin g.natDegree) F //
      aeval X₁ p = rowCompanion g.natDegree g}] :
    Fintype.card {X₁ : Matrix (Fin g.natDegree) (Fin g.natDegree) F //
      aeval X₁ p = rowCompanion g.natDegree g} =
    Fintype.card {μ : IntermediateField.adjoin F ({lam_j} : Set (AlgebraicClosure F)) //
      p.eval₂ (algebraMap F (IntermediateField.adjoin F ({lam_j} : Set (AlgebraicClosure F)))) μ =
        ⟨lam_j, IntermediateField.mem_adjoin_simple_self F lam_j⟩} :=
  Fintype.card_congr (drazinCompanionSolEquiv hg hirr hroot p).symm

private lemma aeval_conj_eq {n : ℕ} {F : Type*} [Field F]
    {T : Matrix (Fin n) (Fin n) F} (hT : IsUnit T)
    (Y : Matrix (Fin n) (Fin n) F) (p : F[X]) :
    aeval (T⁻¹ * Y * T) p = T⁻¹ * aeval Y p * T := by
  have hT_det : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hT
  have hTinv_mul : T⁻¹ * T = 1 := Matrix.nonsing_inv_mul T hT_det
  have hT_mul_inv : T * T⁻¹ = 1 := Matrix.mul_nonsing_inv T hT_det
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ => rw [map_add, h₁, h₂, map_add, Matrix.mul_add, Matrix.add_mul]
  | monomial k c =>
    induction k with
    | zero =>
      simp only [Polynomial.monomial_zero_left, aeval_C]
      rw [← Algebra.commutes c (T⁻¹), Matrix.mul_assoc, hTinv_mul, Matrix.mul_one]
    | succ k ihk =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial] at ihk ⊢
      have hstep : Polynomial.C c * Polynomial.X ^ (k + 1) =
          (Polynomial.C c * Polynomial.X ^ k) * Polynomial.X := by ring
      rw [hstep, map_mul (aeval _) (Polynomial.C c * Polynomial.X ^ k) Polynomial.X,
        map_mul (aeval Y) (Polynomial.C c * Polynomial.X ^ k) Polynomial.X,
        ihk, aeval_X, aeval_X]
      calc T⁻¹ * aeval Y (Polynomial.C c * Polynomial.X ^ k) * T * (T⁻¹ * Y * T)
          = T⁻¹ * (aeval Y (Polynomial.C c * Polynomial.X ^ k) * (T * T⁻¹) * Y) * T := by
              simp [Matrix.mul_assoc]
        _ = T⁻¹ * (aeval Y (Polynomial.C c * Polynomial.X ^ k) * Y) * T := by
              rw [hT_mul_inv, Matrix.mul_one]

private lemma aeval_reindex_eq {m n R : Type*} [CommRing R]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (M : Matrix m m R) (e : m ≃ n) (p : R[X]) :
    aeval (M.reindex e e) p = (aeval M p).reindex e e := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ =>
    rw [map_add, h₁, h₂, map_add]
    ext a b
    simp [Matrix.add_apply]
  | monomial k c =>
    have hpow : ∀ s : ℕ, (M.reindex e e) ^ s = (M ^ s).reindex e e := by
      intro s; induction s with
      | zero => ext i j; simp [Matrix.one_apply]
      | succ s ihs =>
        rw [pow_succ, ihs, pow_succ]
        ext a b
        simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
        rw [← e.symm.sum_comp]
    rw [aeval_monomial, aeval_monomial, hpow]
    ext a b
    simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply]

private lemma aeval_blockDiagonal_reindex_eq {F : Type*} [Field F] {n r : ℕ}
    {g : Fin r → F[X]} {d : Fin r → ℕ}
    (hn : ∑ j : Fin r, d j * (g j).natDegree = n)
    (Yblk : ∀ j : Fin r, Matrix (Fin (d j * (g j).natDegree))
      (Fin (d j * (g j).natDegree)) F)
    (p : F[X])
    (hY : ∀ j : Fin r, aeval (Yblk j) p = companionJordanBlockFin (g j) (d j)) :
    aeval ((Matrix.blockDiagonal' Yblk).reindex
      (finSigmaFinEquiv.trans (finCongr hn)) (finSigmaFinEquiv.trans (finCongr hn))) p =
      companionJordanFormFin g d hn := by
  rw [companionJordanFormFin_def, companionJordanForm_def, aeval_reindex_eq]
  congr 1
  have haeval_bd : ∀ q : F[X], aeval (Matrix.blockDiagonal' Yblk) q =
      Matrix.blockDiagonal' fun j : Fin r ↦ aeval (Yblk j) q := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ =>
      rw [map_add, h₁, h₂]
      ext ⟨i₁, c₁⟩ ⟨i₂, c₂⟩
      simp only [Matrix.add_apply, Matrix.blockDiagonal'_apply, map_add]
      split_ifs <;> simp
    | monomial k c =>
      induction k with
      | zero =>
        simp only [Polynomial.monomial_zero_left, aeval_C]
        ext ⟨i₁, c₁⟩ ⟨i₂, c₂⟩
        simp only [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply,
          Matrix.blockDiagonal'_apply]
        by_cases hi : i₁ = i₂
        · cases hi; simp
        · rw [dite_eq_right hi, ite_eq_right (fun h ↦ hi (congr_arg Sigma.fst h))]
      | succ k ihk =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial] at ihk ⊢
        have hstep : Polynomial.C c * Polynomial.X ^ (k + 1) =
            (Polynomial.C c * Polynomial.X ^ k) * Polynomial.X := by ring
        simp only [hstep, map_mul, aeval_X, ihk]
        ext ⟨i₁, c₁⟩ ⟨i₂, c₂⟩
        simp only [Matrix.mul_apply, Matrix.blockDiagonal'_apply, Fintype.sum_sigma]
        by_cases hi : i₁ = i₂
        · cases hi
          rw [Finset.sum_eq_single i₁
            (fun l _ hne ↦ Finset.sum_eq_zero fun u _ ↦ by simp [Ne.symm hne])
            (fun h ↦ absurd (Finset.mem_univ _) h)]
          simp
        · rw [dite_eq_right hi]
          refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun u _ ↦ ?_
          by_cases hil : i₁ = l
          · cases hil; simp [hi]
          · simp [hil]
  rw [haeval_bd p]
  ext ⟨i₁, c₁⟩ ⟨i₂, c₂⟩
  simp only [Matrix.blockDiagonal'_apply, hY]

/-- **Theorem 7.1(iii) ((iii), lines 951–974):**
Let `A = T⁻¹ * companionJordanFormFin g d hn * T` over a field `F` with
monic irreducible `g_j` and `1 ≤ d_j`. Suppose that for each `j`, choosing a root
`λ_j : AlgebraicClosure F` of `g_j`, there is a solution `μ_j ∈ F(λ_j)` to `p(μ_j) = λ_j` such that
whenever `1 < d_j`, the associated Drazin block `X_{1,j} = drazinCompanionMat (hg j) (hirr j)
(hroot j) μ_j`
satisfies `IsUnit (kronDivDiffMat p X_{1,j})`. Then there exists a solution `X` of `aeval X p = A`
of the explicit block-Toeplitz form `X = T⁻¹ * (Y_1 ⊕ ⋯ ⊕ Y_r) * T`, where `Y_j =
upperToeplitzMatrixFin Xseq_j`
has `Xseq_j 0 = X_{1,j}` and unique superdiagonal blocks `Xseq_j s` (`1 ≤ s < d_j`) determined by
Equations  and . -/
theorem thm_main_iii {F : Type*} [Field F] {n r : ℕ}
    {A T : Matrix (Fin n) (Fin n) F}
    {g : Fin r → F[X]} {d : Fin r → ℕ}
    (hg : ∀ j, (g j).Monic) (hirr : ∀ j, Irreducible (g j)) (hd : ∀ j, 1 ≤ d j)
    (hn : ∑ j : Fin r, d j * (g j).natDegree = n)
    (hT : IsUnit T)
    (hA : A = T⁻¹ * companionJordanFormFin g d hn * T)
    (p : F[X])
    (lam : ∀ _ : Fin r, AlgebraicClosure F)
    (hroot : ∀ j : Fin r, ((g j).map (algebraMap F (AlgebraicClosure F))).IsRoot (lam j))
    (hsol : ∀ j : Fin r,
      ∃ μ : IntermediateField.adjoin F ({lam j} : Set (AlgebraicClosure F)),
        p.eval₂ (algebraMap F (IntermediateField.adjoin F ({lam j} : Set (AlgebraicClosure F)))) μ =
          ⟨lam j, IntermediateField.mem_adjoin_simple_self F (lam j)⟩ ∧
        (1 < d j →
          IsUnit (kronDivDiffMat p (drazinCompanionMat (hg j) (hirr j) (hroot j) μ)))) :
    ∃ (Xseq : ∀ j : Fin r, Fin (d j) → Matrix (Fin (g j).natDegree) (Fin (g j).natDegree) F),
      (∀ j, aeval (upperToeplitzMatrixFin (Xseq j)) p = companionJordanBlockFin (g j) (d j)) ∧
      aeval (T⁻¹ *
        ((Matrix.blockDiagonal' fun j : Fin r ↦ upperToeplitzMatrixFin (Xseq j)).reindex
          (finSigmaFinEquiv.trans (finCongr hn))
          (finSigmaFinEquiv.trans (finCongr hn))) * T) p = A := by
  choose μ hμ hdet using hsol
  have hY_exists : ∀ j : Fin r,
      ∃ Xseq_j : Fin (d j) → Matrix (Fin (g j).natDegree) (Fin (g j).natDegree) F,
        aeval (upperToeplitzMatrixFin Xseq_j) p = companionJordanBlockFin (g j) (d j) := by
    intro j
    have hdj1 := hd j
    let X₁ := drazinCompanionMat (hg j) (hirr j) (hroot j) (μ j)
    have hX₁ : aeval X₁ p = rowCompanion (g j).natDegree (g j) :=
      (aeval_drazinCompanionMat_eq_iff (hg j) (hirr j) (hroot j) p (μ j)).mpr (hμ j)
    by_cases hd1 : d j = 1
    · refine ⟨fun _ ↦ X₁, ?_⟩
      rw [aeval_upperToeplitzMatrixFin_eq_companionJordanBlockFin_iff (g j) (hd j) _ p]
      exact ⟨hX₁, fun s hs1 ↦ by have := s.isLt; omega⟩
    · obtain ⟨Xseq_j, ⟨_, hsol_j⟩, _⟩ :=
        existsUnique_upperToeplitz_sol_of_isUnit (g j) (hd j) p hX₁ (hdet j (by omega))
      exact ⟨Xseq_j, hsol_j⟩
  choose Xseq hXseq_sol using hY_exists
  refine ⟨Xseq, hXseq_sol, ?_⟩
  let e : (Σ j : Fin r, Fin (d j * (g j).natDegree)) ≃ Fin n :=
    finSigmaFinEquiv.trans (finCongr hn)
  let Y_core : Matrix (Fin n) (Fin n) F :=
    (Matrix.blockDiagonal' fun j : Fin r ↦ upperToeplitzMatrixFin (Xseq j)).reindex e e
  rw [aeval_conj_eq hT Y_core p, aeval_blockDiagonal_reindex_eq hn _ p hXseq_sol, ← hA]

/-- **Theorem 7.1(iv) ((iv), lines 975–977):**
Let `A` be nonderogatory over a characteristic-zero field `F` with companion-Jordan form
`A = T⁻¹ * companionJordanFormFin g d hn * T` where the monic irreducible `g_j` are pairwise
coprime. If for every `j` with `1 < d_j` and every solution `X_{1,j}` of
`aeval X_{1,j} p = rowCompanion (g_j).natDegree (g_j)`, the invertibility condition
`IsUnit (kronDivDiffMat p X_{1,j})` holds, then the solution set `{X | aeval X p = A}` is in
bijection with the product of fibers `∀ j : Fin r, {μ : F(λ_j) // p(μ) = λ_j}`, hence has exact
cardinality `∏ j : Fin r, m_j`. -/
noncomputable def thm_main_iv_equiv {F : Type*} [Field F] [CharZero F] {n r : ℕ}
    {A T : Matrix (Fin n) (Fin n) F}
    {g : Fin r → F[X]} {d : Fin r → ℕ}
    (hg : ∀ j, (g j).Monic) (hirr : ∀ j, Irreducible (g j)) (hd : ∀ j, 1 ≤ d j)
    (hcop : Pairwise fun i j : Fin r ↦ IsCoprime (g i) (g j))
    (hn : ∑ j : Fin r, d j * (g j).natDegree = n)
    (hT : IsUnit T)
    (hA : A = T⁻¹ * companionJordanFormFin g d hn * T)
    (p : F[X])
    (lam : ∀ _ : Fin r, AlgebraicClosure F)
    (hroot : ∀ j : Fin r, ((g j).map (algebraMap F (AlgebraicClosure F))).IsRoot (lam j))
    (hdet_all : ∀ (j : Fin r) (_ : 1 < d j)
      (X₁ : Matrix (Fin (g j).natDegree) (Fin (g j).natDegree) F),
      aeval X₁ p = rowCompanion (g j).natDegree (g j) → IsUnit (kronDivDiffMat p X₁)) :
    {X : Matrix (Fin n) (Fin n) F // aeval X p = A} ≃
      (∀ j : Fin r, {μ : IntermediateField.adjoin F ({lam j} : Set (AlgebraicClosure F)) //
        p.eval₂ (algebraMap F (IntermediateField.adjoin F ({lam j} : Set (AlgebraicClosure F)))) μ =
          ⟨lam j, IntermediateField.mem_adjoin_simple_self F (lam j)⟩}) := by
  let e : (Σ j : Fin r, Fin (d j * (g j).natDegree)) ≃ Fin n :=
    finSigmaFinEquiv.trans (finCongr hn)
  have hT_det : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hT
  have hT_mul_inv : T * T⁻¹ = 1 := Matrix.mul_nonsing_inv T hT_det
  -- Each block `j` has a unique Toeplitz lift `liftSeq j X₁` of `X₁`
  have huniq_block : ∀ (j : Fin r)
      (X₁ : {X₁ : Matrix (Fin (g j).natDegree) (Fin (g j).natDegree) F //
      aeval X₁ p = rowCompanion (g j).natDegree (g j)}),
      ∃! Xseq_j : Fin (d j) → Matrix (Fin (g j).natDegree) (Fin (g j).natDegree) F,
        Xseq_j ⟨0, hd j⟩ = X₁.1 ∧
        aeval (upperToeplitzMatrixFin Xseq_j) p = companionJordanBlockFin (g j) (d j) := by
    intro j X₁
    have hdj1 := hd j
    by_cases hd1 : d j = 1
    · refine ⟨fun _ ↦ X₁.1, ⟨rfl, ?_⟩, ?_⟩
      · rw [aeval_upperToeplitzMatrixFin_eq_companionJordanBlockFin_iff (g j) (hd j) _ p]
        exact ⟨X₁.2, fun s hs1 ↦ by have := s.isLt; omega⟩
      · rintro Yseq ⟨hY0, _⟩
        ext s r c
        have hs0 : s = ⟨0, hd j⟩ := Fin.ext (by have := s.isLt; omega)
        subst hs0
        exact congr_fun₂ hY0 r c
    · exact existsUnique_upperToeplitz_sol_of_isUnit (g j) (hd j) p X₁.2
        (hdet_all j (by omega) X₁.1 X₁.2)
  choose liftSeq hlift_spec hlift_uniq using huniq_block
  refine
    { toFun := fun ⟨X, hX⟩ j ↦
        let Xseq := Classical.choose (prop_formofX hg hirr hd hcop hn hT hA p hX)
        have hspec := Classical.choose_spec (prop_formofX hg hirr hd hcop hn hT hA p hX)
        have h0 : aeval (Xseq j ⟨0, hd j⟩) p = rowCompanion (g j).natDegree (g j) :=
          ((aeval_upperToeplitzMatrixFin_eq_companionJordanBlockFin_iff (g j) (hd j) (Xseq j) p).mp
            (hspec.2.2.1 j)).1
        (drazinCompanionSolEquiv (hg j) (hirr j) (hroot j) p).symm ⟨Xseq j ⟨0, hd j⟩, h0⟩
      invFun := fun μ ↦
        let X₁_j : ∀ j : Fin r, {X₁ : Matrix (Fin (g j).natDegree) (Fin (g j).natDegree) F //
            aeval X₁ p = rowCompanion (g j).natDegree (g j)} := fun j ↦
          drazinCompanionSolEquiv (hg j) (hirr j) (hroot j) p (μ j)
        let Xseq : ∀ j : Fin r, Fin (d j) → Matrix (Fin (g j).natDegree) (Fin (g j).natDegree) F :=
          fun j ↦ liftSeq j (X₁_j j)
        ⟨T⁻¹ * ((Matrix.blockDiagonal' fun j : Fin r ↦ upperToeplitzMatrixFin (Xseq j)).reindex
            e e) * T, by
          have haeval_core : aeval
              ((Matrix.blockDiagonal' fun j : Fin r ↦ upperToeplitzMatrixFin (Xseq j)).reindex
                e e) p =
              companionJordanFormFin g d hn :=
            aeval_blockDiagonal_reindex_eq hn _ p fun j ↦ (hlift_spec j (X₁_j j)).2
          rw [aeval_conj_eq hT _ p, haeval_core, ← hA]⟩
      left_inv := by
        rintro ⟨X, hX⟩
        apply Subtype.ext
        dsimp only
        let Xseq := Classical.choose (prop_formofX hg hirr hd hcop hn hT hA p hX)
        have hspec := Classical.choose_spec (prop_formofX hg hirr hd hcop hn hT hA p hX)
        have hseq_eq : ∀ j : Fin r,
            liftSeq j (drazinCompanionSolEquiv (hg j) (hirr j) (hroot j) p
              ((drazinCompanionSolEquiv (hg j) (hirr j) (hroot j) p).symm
                ⟨Xseq j ⟨0, hd j⟩,
                  ((aeval_upperToeplitzMatrixFin_eq_companionJordanBlockFin_iff (g j) (hd j)
                    (Xseq j) p).mp (hspec.2.2.1 j)).1⟩)) = Xseq j := by
          intro j
          rw [Equiv.apply_symm_apply]
          exact (hlift_uniq j _ (Xseq j) ⟨rfl, hspec.2.2.1 j⟩).symm
        refine Eq.trans ?_ hspec.2.2.2.symm
        congr 3
        ext ⟨i₁, c₁⟩ ⟨i₂, c₂⟩
        simp only [Matrix.blockDiagonal'_apply]
        split_ifs
        · rw [hseq_eq]
        · rfl
      right_inv := by
        intro μ
        ext j
        dsimp only
        let Y := T⁻¹ * ((Matrix.blockDiagonal' fun i : Fin r ↦
          upperToeplitzMatrixFin
                (liftSeq i (drazinCompanionSolEquiv (hg i) (hirr i) (hroot i) p (μ i)))).reindex
                e e) * T
        have hY : aeval Y p = A := by
          have haeval_core : aeval ((Matrix.blockDiagonal' fun i : Fin r ↦
              upperToeplitzMatrixFin
                (liftSeq i (drazinCompanionSolEquiv (hg i) (hirr i) (hroot i) p (μ i)))).reindex
                e e) p =
              companionJordanFormFin g d hn :=
            aeval_blockDiagonal_reindex_eq hn _ p fun i ↦ (hlift_spec i _).2
          simp only [Y]
          rw [aeval_conj_eq hT _ p, haeval_core, ← hA]
        let Xseq := Classical.choose (prop_formofX hg hirr hd hcop hn hT hA p hY)
        have hspec := Classical.choose_spec (prop_formofX hg hirr hd hcop hn hT hA p hY)
        have hbd_eq : Matrix.blockDiagonal' (fun i : Fin r ↦ upperToeplitzMatrixFin (Xseq i)) =
            Matrix.blockDiagonal' (fun i : Fin r ↦
              upperToeplitzMatrixFin
                (liftSeq i (drazinCompanionSolEquiv (hg i) (hirr i) (hroot i) p (μ i)))) := by
          have h1 : T * Y * T⁻¹ =
              (Matrix.blockDiagonal' fun i : Fin r ↦ upperToeplitzMatrixFin (Xseq i)).reindex
                e e := by
            rw [hspec.2.2.2]
            calc T * (T⁻¹ * ((Matrix.blockDiagonal' fun i : Fin r ↦
                  upperToeplitzMatrixFin (Xseq i)).reindex e e) * T) * T⁻¹
                = (T * T⁻¹) * ((Matrix.blockDiagonal' fun i : Fin r ↦
                  upperToeplitzMatrixFin (Xseq i)).reindex e e) * (T * T⁻¹) := by
                  simp only [Matrix.mul_assoc]
              _ = _ := by rw [hT_mul_inv, Matrix.one_mul, Matrix.mul_one]
          have h2 : T * Y * T⁻¹ =
              (Matrix.blockDiagonal' fun i : Fin r ↦
                upperToeplitzMatrixFin
                (liftSeq i (drazinCompanionSolEquiv (hg i) (hirr i) (hroot i) p (μ i)))).reindex
                e e := by
            simp only [Y]
            calc T * (T⁻¹ * ((Matrix.blockDiagonal' fun i : Fin r ↦
                  upperToeplitzMatrixFin
                    (liftSeq i (drazinCompanionSolEquiv (hg i) (hirr i) (hroot i) p (μ i)))).reindex
                    e e) * T) * T⁻¹
                = (T * T⁻¹) * ((Matrix.blockDiagonal' fun i : Fin r ↦
                  upperToeplitzMatrixFin
                    (liftSeq i (drazinCompanionSolEquiv (hg i) (hirr i) (hroot i) p (μ i)))).reindex
                    e e) * (T * T⁻¹) := by
                  simp only [Matrix.mul_assoc]
              _ = _ := by rw [hT_mul_inv, Matrix.one_mul, Matrix.mul_one]
          exact (Matrix.reindex e e).injective (h1.symm.trans h2)
        have h0_eq : Xseq j ⟨0, hd j⟩ =
            (drazinCompanionSolEquiv (hg j) (hirr j) (hroot j) p (μ j)).1 := by
          ext r' c'
          have hj' := congr_fun₂ hbd_eq
            ⟨j, finProdFinEquiv (⟨0, hd j⟩, r')⟩
            ⟨j, finProdFinEquiv (⟨0, hd j⟩, c')⟩
          simpa [Matrix.blockDiagonal'_apply, upperToeplitzMatrixFin_def, upperToeplitzMatrix_apply,
            (hlift_spec j _).1] using hj'
        have hsub_eq : (⟨Xseq j ⟨0, hd j⟩,
            ((aeval_upperToeplitzMatrixFin_eq_companionJordanBlockFin_iff (g j) (hd j)
              (Xseq j) p).mp (hspec.2.2.1 j)).1⟩ :
            {X₁ : Matrix (Fin (g j).natDegree) (Fin (g j).natDegree) F //
              aeval X₁ p = rowCompanion (g j).natDegree (g j)}) =
            drazinCompanionSolEquiv (hg j) (hirr j) (hroot j) p (μ j) :=
          Subtype.ext h0_eq
        rw [hsub_eq, Equiv.symm_apply_apply] }

/-- **Theorem 7.1(iv) cardinality formula ((iv), line 977):**
Under the hypotheses of `thm_main_iv_equiv`, when each fiber has cardinality `m j`, the total
number of solutions `X` of `aeval X p = A` is `∏ j : Fin r, m j`. -/
theorem thm_main_iv_card {F : Type*} [Field F] [CharZero F] {n r : ℕ}
    {A T : Matrix (Fin n) (Fin n) F}
    {g : Fin r → F[X]} {d : Fin r → ℕ}
    (hg : ∀ j, (g j).Monic) (hirr : ∀ j, Irreducible (g j)) (hd : ∀ j, 1 ≤ d j)
    (hcop : Pairwise fun i j : Fin r ↦ IsCoprime (g i) (g j))
    (hn : ∑ j : Fin r, d j * (g j).natDegree = n)
    (hT : IsUnit T)
    (hA : A = T⁻¹ * companionJordanFormFin g d hn * T)
    (p : F[X])
    (lam : ∀ _ : Fin r, AlgebraicClosure F)
    (hroot : ∀ j : Fin r, ((g j).map (algebraMap F (AlgebraicClosure F))).IsRoot (lam j))
    (hdet_all : ∀ (j : Fin r) (_ : 1 < d j)
      (X₁ : Matrix (Fin (g j).natDegree) (Fin (g j).natDegree) F),
      aeval X₁ p = rowCompanion (g j).natDegree (g j) → IsUnit (kronDivDiffMat p X₁))
    [Fintype {X : Matrix (Fin n) (Fin n) F // aeval X p = A}]
    [∀ j : Fin r, Fintype {μ : IntermediateField.adjoin F ({lam j} : Set (AlgebraicClosure F)) //
      p.eval₂ (algebraMap F (IntermediateField.adjoin F ({lam j} : Set (AlgebraicClosure F)))) μ =
        ⟨lam j, IntermediateField.mem_adjoin_simple_self F (lam j)⟩}] :
    Fintype.card {X : Matrix (Fin n) (Fin n) F // aeval X p = A} =
      ∏ j : Fin r, Fintype.card
        {μ : IntermediateField.adjoin F ({lam j} : Set (AlgebraicClosure F)) //
          p.eval₂
            (algebraMap F (IntermediateField.adjoin F ({lam j} : Set (AlgebraicClosure F)))) μ =
            ⟨lam j, IntermediateField.mem_adjoin_simple_self F (lam j)⟩} := by
  rw [Fintype.card_congr
    (thm_main_iv_equiv hg hirr hd hcop hn hT hA p lam hroot hdet_all), Fintype.card_pi]

/-- **Theorem 7.1(v) ((v), lines 978–980):**
If each block `j` admits a block-Toeplitz solution `Xseq j` of
`aeval (upperToeplitzMatrixFin (Xseq j)) p = companionJordanBlockFin (g j) (d j)` and for at
least one index `j₀` with `1 < d j₀` the determinant condition fails
(`¬ IsUnit (kronDivDiffMat p (Xseq j₀ ⟨0, _⟩))`), then `aeval X p = A` has infinitely many
solutions `X : Matrix (Fin n) (Fin n) F`. -/
theorem thm_main_v {F : Type*} [Field F] [CharZero F] {n r : ℕ}
    {A T : Matrix (Fin n) (Fin n) F}
    {g : Fin r → F[X]} {d : Fin r → ℕ}
    (hd : ∀ j, 1 ≤ d j)
    (hn : ∑ j : Fin r, d j * (g j).natDegree = n)
    (hT : IsUnit T)
    (hA : A = T⁻¹ * companionJordanFormFin g d hn * T)
    (p : F[X])
    (Xseq : ∀ j : Fin r, Fin (d j) → Matrix (Fin (g j).natDegree) (Fin (g j).natDegree) F)
    (hsol : ∀ j : Fin r,
      aeval (upperToeplitzMatrixFin (Xseq j)) p = companionJordanBlockFin (g j) (d j))
    (j₀ : Fin r) (hdj₀ : 1 < d j₀)
    (hnot_unit : ¬ IsUnit (kronDivDiffMat p (Xseq j₀ ⟨0, hd j₀⟩))) :
    Set.Infinite {X : Matrix (Fin n) (Fin n) F | aeval X p = A} := by
  have : Infinite F := Infinite.of_injective (Nat.cast : ℕ → F) Nat.cast_injective
  let e : (Σ j : Fin r, Fin (d j * (g j).natDegree)) ≃ Fin n :=
    finSigmaFinEquiv.trans (finCongr hn)
  have hT_det : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hT
  have hT_mul_inv : T * T⁻¹ = 1 := Matrix.mul_nonsing_inv T hT_det
  have hinf_j₀ := infinite_upperToeplitz_sol_of_not_isUnit
    (g j₀) (by omega) p (Xseq j₀) (hsol j₀) hnot_unit
  let embed : Matrix (Fin (d j₀ * (g j₀).natDegree)) (Fin (d j₀ * (g j₀).natDegree)) F →
      Matrix (Fin n) (Fin n) F := fun Y₀ ↦
    let Yblk : ∀ j : Fin r, Matrix (Fin (d j * (g j).natDegree))
        (Fin (d j * (g j).natDegree)) F := fun j ↦
      if h : j = j₀ then h ▸ Y₀ else upperToeplitzMatrixFin (Xseq j)
    T⁻¹ * ((Matrix.blockDiagonal' Yblk).reindex e e) * T
  have hembed_inj : Function.Injective embed := by
    intro Y₁ Y₂ heq
    have h1 : (Matrix.blockDiagonal' fun j : Fin r ↦
        if h : j = j₀ then h ▸ Y₁ else upperToeplitzMatrixFin (Xseq j)) =
        (Matrix.blockDiagonal' fun j : Fin r ↦
          if h : j = j₀ then h ▸ Y₂ else upperToeplitzMatrixFin (Xseq j)) := by
      have hconj := congr_arg (fun M ↦ T * M * T⁻¹) heq
      simp only [embed] at hconj
      have hconj' : ((Matrix.blockDiagonal' fun j : Fin r ↦
          if h : j = j₀ then h ▸ Y₁ else upperToeplitzMatrixFin (Xseq j)).reindex e e) =
          ((Matrix.blockDiagonal' fun j : Fin r ↦
            if h : j = j₀ then h ▸ Y₂ else upperToeplitzMatrixFin (Xseq j)).reindex e e) := by
        calc _ = (T * T⁻¹) * ((Matrix.blockDiagonal' fun j : Fin r ↦
              if h : j = j₀ then h ▸ Y₁ else upperToeplitzMatrixFin (Xseq j)).reindex e e) *
              (T * T⁻¹) := by rw [hT_mul_inv, Matrix.one_mul, Matrix.mul_one]
          _ = T * (T⁻¹ * ((Matrix.blockDiagonal' fun j : Fin r ↦
              if h : j = j₀ then h ▸ Y₁ else upperToeplitzMatrixFin (Xseq j)).reindex e e) * T) *
              T⁻¹ := by simp only [Matrix.mul_assoc]
          _ = T * (T⁻¹ * ((Matrix.blockDiagonal' fun j : Fin r ↦
              if h : j = j₀ then h ▸ Y₂ else upperToeplitzMatrixFin (Xseq j)).reindex e e) * T) *
              T⁻¹ := hconj
          _ = (T * T⁻¹) * ((Matrix.blockDiagonal' fun j : Fin r ↦
              if h : j = j₀ then h ▸ Y₂ else upperToeplitzMatrixFin (Xseq j)).reindex e e) *
              (T * T⁻¹) := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [hT_mul_inv, Matrix.one_mul, Matrix.mul_one]
      exact (Matrix.reindex e e).injective hconj'
    ext a b
    have hj := congr_fun₂ h1 ⟨j₀, a⟩ ⟨j₀, b⟩
    simpa [Matrix.blockDiagonal'_apply] using hj
  have hembed_maps : Set.MapsTo embed
      {Y₀ : Matrix (Fin (d j₀ * (g j₀).natDegree)) (Fin (d j₀ * (g j₀).natDegree)) F |
        aeval Y₀ p = companionJordanBlockFin (g j₀) (d j₀)}
      {X : Matrix (Fin n) (Fin n) F | aeval X p = A} := by
    intro Y₀ hY₀
    change aeval (embed Y₀) p = A
    let Yblk : ∀ j : Fin r, Matrix (Fin (d j * (g j).natDegree))
        (Fin (d j * (g j).natDegree)) F := fun j ↦
      if h : j = j₀ then h ▸ Y₀ else upperToeplitzMatrixFin (Xseq j)
    have hYblk_aeval : ∀ j : Fin r, aeval (Yblk j) p = companionJordanBlockFin (g j) (d j) := by
      intro j
      by_cases hj : j = j₀
      · subst hj; simpa [Yblk] using hY₀
      · simp [Yblk, hj, hsol j]
    have haeval_core : aeval ((Matrix.blockDiagonal' Yblk).reindex e e) p =
        companionJordanFormFin g d hn :=
      aeval_blockDiagonal_reindex_eq hn Yblk p hYblk_aeval
    simp only [embed]
    rw [aeval_conj_eq hT _ p, haeval_core, ← hA]
  exact (hinf_j₀.image hembed_inj.injOn).mono hembed_maps.image_subset

/-- **Theorem 1.1 (, lines 86–92):**
Summary theorem combining necessity of fiber solvability in `F(λ_j)` (`thm_main_i`) and
sufficiency with explicit block-Toeplitz construction (`thm_main_iii`). -/
theorem thm_main_intro {F : Type*} [Field F] {n r : ℕ}
    {A T : Matrix (Fin n) (Fin n) F}
    {g : Fin r → F[X]} {d : Fin r → ℕ}
    (hg : ∀ j, (g j).Monic) (hirr : ∀ j, Irreducible (g j)) (hd : ∀ j, 1 ≤ d j)
    (hn : ∑ j : Fin r, d j * (g j).natDegree = n)
    (hT : IsUnit T)
    (hA : A = T⁻¹ * companionJordanFormFin g d hn * T)
    (hA_nonderog : IsNonderogatory A)
    (p : F[X]) :
    ((∃ X : Matrix (Fin n) (Fin n) F, aeval X p = A) →
      ∀ (lam_j : AlgebraicClosure F),
        (A.charpoly.map (algebraMap F (AlgebraicClosure F))).IsRoot lam_j →
        ∃ μ : IntermediateField.adjoin F ({lam_j} : Set (AlgebraicClosure F)),
          p.eval₂
            (algebraMap F (IntermediateField.adjoin F ({lam_j} : Set (AlgebraicClosure F)))) μ =
            ⟨lam_j, IntermediateField.mem_adjoin_simple_self F lam_j⟩) ∧
    (∀ (lam : ∀ _ : Fin r, AlgebraicClosure F)
      (hroot : ∀ j : Fin r, ((g j).map (algebraMap F (AlgebraicClosure F))).IsRoot (lam j)),
      (∀ j : Fin r,
        ∃ μ : IntermediateField.adjoin F ({lam j} : Set (AlgebraicClosure F)),
          p.eval₂
            (algebraMap F (IntermediateField.adjoin F ({lam j} : Set (AlgebraicClosure F)))) μ =
            ⟨lam j, IntermediateField.mem_adjoin_simple_self F (lam j)⟩ ∧
          (1 < d j →
            IsUnit (kronDivDiffMat p (drazinCompanionMat (hg j) (hirr j) (hroot j) μ)))) →
      ∃ X : Matrix (Fin n) (Fin n) F, aeval X p = A) :=
  ⟨fun ⟨_, hX⟩ _ hlam ↦ thm_main_i hA_nonderog hX hlam,
   fun lam hroot hsol ↦
     let ⟨_, _, hX⟩ := thm_main_iii hg hirr hd hn hT hA p lam hroot hsol
     ⟨_, hX⟩⟩

end MainTheorems

/-! ### Post-Theorem 7.1 Remarks and Section 7 Complex-Solutions Erratum -/

section PostTheoremRemarks

/-- **Remark on the derogatory case (sufficient block condition, lines 998–999):**
Even when `A` is derogatory, if `A = T⁻¹ * companionJordanFormFin g d hn * T` and each block
equation `aeval Y_j p = companionJordanBlockFin (g j) (d j)` has a solution `Y_j` over `F`, then
`X = T⁻¹ * (Y_1 ⊕ ⋯ ⊕ Y_r) * T` solves `aeval X p = A`. -/
theorem remark_derogatory_block_sufficient {F : Type*} [Field F] {n r : ℕ}
    {A T : Matrix (Fin n) (Fin n) F}
    {g : Fin r → F[X]} {d : Fin r → ℕ}
    (hn : ∑ j : Fin r, d j * (g j).natDegree = n)
    (hT : IsUnit T)
    (hA : A = T⁻¹ * companionJordanFormFin g d hn * T)
    (p : F[X])
    (Y : ∀ j : Fin r, Matrix (Fin (d j * (g j).natDegree))
      (Fin (d j * (g j).natDegree)) F)
    (hY : ∀ j : Fin r, aeval (Y j) p = companionJordanBlockFin (g j) (d j)) :
    ∃ X : Matrix (Fin n) (Fin n) F, aeval X p = A := by
  let e : (Σ j : Fin r, Fin (d j * (g j).natDegree)) ≃ Fin n :=
    finSigmaFinEquiv.trans (finCongr hn)
  refine ⟨T⁻¹ * ((Matrix.blockDiagonal' Y).reindex e e) * T, ?_⟩
  have haeval_core : aeval ((Matrix.blockDiagonal' Y).reindex e e) p =
      companionJordanFormFin g d hn :=
    aeval_blockDiagonal_reindex_eq hn Y p hY
  rw [aeval_conj_eq hT _ p, haeval_core, ← hA]

/-- **Remark on the derogatory case non-block solution (line 1000):**
For the derogatory matrix `A = I₂` over `ℚ` and `p(λ) = λ²`, the non-diagonal rational matrix
`X = !![1/2, 1; 3/4, -1/2]` satisfies `X^2 = 1`. -/
theorem remark_derogatory_non_block_example :
    let M : Matrix (Fin 2) (Fin 2) ℚ := !![1 / 2, 1; 3 / 4, -1 / 2]
    aeval M (X ^ 2 : ℚ[X]) = (1 : Matrix (Fin 2) (Fin 2) ℚ) ∧
    M 0 1 ≠ 0 := by
  dsimp only
  rw [aeval_X_pow]
  refine ⟨?_, by norm_num⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pow_two, Matrix.mul_apply] <;> norm_num

private lemma isNonderogatory_of_charpoly_eq_X_sq (A : Matrix (Fin 2) (Fin 2) ℚ)
    (hcp : A.charpoly = X ^ 2) (h01 : A 0 1 ≠ 0) :
    IsNonderogatory A := by
  rw [isNonderogatory_def, hcp]
  symm
  refine Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    (minpoly.monic (Algebra.IsIntegral.isIntegral (R := ℚ) A)) (Polynomial.monic_X_pow 2)
    (by rw [← hcp]; exact minpoly.dvd ℚ A (Matrix.aeval_self_charpoly A)) ?_
  have hdeg_ge : 2 ≤ (minpoly ℚ A).natDegree := by
    by_contra hlt
    have hdeg_le : (minpoly ℚ A).natDegree ≤ 1 := by omega
    have haev := minpoly.aeval ℚ A
    rw [Polynomial.eq_X_add_C_of_natDegree_le_one hdeg_le] at haev
    have h01' := congr_fun₂ haev 0 1
    have hcoeff1 : (minpoly ℚ A).coeff 1 = 0 := by
      simpa [Algebra.algebraMap_eq_smul_one, h01] using h01'
    have hpos := minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral (R := ℚ) A)
    have hdeg0 : (minpoly ℚ A).natDegree = 0 := by
      rw [Polynomial.eq_X_add_C_of_natDegree_le_one hdeg_le, hcoeff1]
      simp
    omega
  rw [Polynomial.natDegree_X_pow]
  exact hdeg_ge

/-- **Counterexample to Section 7, "Remark on complex solutions" (`arXiv:2205.15682v1`):**
Let `A = !![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ` (`J_2(0)`) and `p(λ) = λ^4 + λ^2 : ℚ[X]`.
1. `A` is nonderogatory (`minpoly ℚ A = A.charpoly = X^2`), with unique eigenvalue `λ_1 = 0`.
2. The minimal field extension `ℍ ⊇ ℚ` such that `p(μ) = 0` has a solution in `ℍ(0) = ℍ` is
   `ℍ = ℚ` itself (`p(0) = 0`).
3. Over `ℂ`, `X_ℂ = !![Complex.I, Complex.I / 2; 0, Complex.I]` satisfies
   `aeval X_ℂ (p.map (algebraMap ℚ ℂ)) = A.map (algebraMap ℚ ℂ)`.
4. Over `ℚ`, no matrix `X : Matrix (Fin 2) (Fin 2) ℚ` satisfies `aeval X p = A`. -/
theorem erratum_complex_solutions_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 0, 0]
    let p : ℚ[X] := X ^ 4 + X ^ 2
    let X_C : Matrix (Fin 2) (Fin 2) ℂ :=
      !![Complex.I, Complex.I / 2; 0, Complex.I]
    IsNonderogatory A ∧
    (∀ μ : AlgebraicClosure ℚ,
      (A.charpoly.map (algebraMap ℚ (AlgebraicClosure ℚ))).IsRoot μ →
      p.eval 0 = 0 ∧ μ = 0) ∧
    aeval X_C (p.map (algebraMap ℚ ℂ)) = A.map (algebraMap ℚ ℂ) ∧
    ¬ ∃ X : Matrix (Fin 2) (Fin 2) ℚ, aeval X p = A := by
  dsimp only
  have hA_cp : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ).charpoly = X ^ 2 := by
    rw [Matrix.charpoly_fin_two]
    simp [pow_two]
  refine ⟨isNonderogatory_of_charpoly_eq_X_sq _ hA_cp (by simp), ?_, ?_, ?_⟩
  · -- Every root `μ` of `A.charpoly` is `0`, and `p.eval 0 = 0`
    intro μ hμ
    rw [hA_cp, Polynomial.map_pow, Polynomial.map_X, Polynomial.IsRoot, Polynomial.eval_pow,
      Polynomial.eval_X, pow_eq_zero_iff (by omega)] at hμ
    exact ⟨by simp, hμ⟩
  · -- `X_C` solves `X_C^4 + X_C^2 = A_C` over `ℂ`
    rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_pow, Polynomial.map_X,
      map_add, aeval_X_pow, aeval_X_pow, show (4 : ℕ) = 2 + 2 from rfl, pow_add]
    ext i j
    fin_cases i <;> fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.add_apply, map_apply, of_apply,
        cons_val', cons_val_zero, eq_ratCast, Rat.cast_zero, pow_two, Matrix.mul_apply,
        Fin.sum_univ_two, cons_val_one, cons_val_fin_one]
      ring_nf
      simp only [Complex.I_sq, show (4 : ℕ) = 2 + 2 from rfl, pow_add]
      norm_num
    · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.add_apply, map_apply, of_apply,
        cons_val', cons_val_one, cons_val_fin_one, cons_val_zero, eq_ratCast, Rat.cast_one,
        pow_two, Matrix.mul_apply, Fin.sum_univ_two]
      ring_nf
      simp only [Complex.I_sq, show (4 : ℕ) = 2 + 2 from rfl, pow_add]
      norm_num
    · simp only [Fin.mk_one, Fin.isValue, Fin.zero_eta, Matrix.add_apply, map_apply, of_apply,
        cons_val', cons_val_one, cons_val_fin_one, cons_val_zero, eq_ratCast, Rat.cast_zero,
        pow_two, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    · simp only [Fin.mk_one, Fin.isValue, Matrix.add_apply, map_apply, of_apply,
        cons_val', cons_val_one, cons_val_fin_one, cons_val_zero, eq_ratCast, Rat.cast_zero,
        pow_two, Matrix.mul_apply, Fin.sum_univ_two]
      ring_nf
      simp only [Complex.I_sq, show (4 : ℕ) = 2 + 2 from rfl, pow_add]
      norm_num
  · -- No `X : Matrix (Fin 2) (Fin 2) ℚ` satisfies `X^4 + X^2 = A`
    rintro ⟨X, hX⟩
    rw [map_add, aeval_X_pow, aeval_X_pow, show (4 : ℕ) = 2 + 2 from rfl, pow_add] at hX
    have hcomm : Commute X (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ) := by
      rw [← hX]
      exact (((Commute.refl X).pow_right 2).mul_right ((Commute.refl X).pow_right 2)).add_right
        ((Commute.refl X).pow_right 2)
    have h10 : X 1 0 = 0 := by
      have h00 := congr_fun₂ hcomm.eq 0 0
      simp [Matrix.mul_apply] at h00
      exact h00.symm
    have hdiag : X 0 0 = X 1 1 := by
      have h01 := congr_fun₂ hcomm.eq 0 1
      linarith [show X 0 0 * 1 + X 0 1 * 0 = 0 * X 0 1 + 1 * X 1 1 by
        simpa [Matrix.mul_apply, Fin.sum_univ_two] using h01]
    have hX00 : (X 0 0) ^ 4 + (X 0 0) ^ 2 = 0 := by
      have h00 := congr_fun₂ hX 0 0
      simp [pow_two, Matrix.mul_apply, h10] at h00
      linarith
    have hX00_zero : X 0 0 = 0 := by
      have hfac : (X 0 0) ^ 2 * ((X 0 0) ^ 2 + 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with hsq | hpos
      · exact sq_eq_zero_iff.mp hsq
      · nlinarith [sq_nonneg (X 0 0)]
    have h01 := congr_fun₂ hX 0 1
    simp [pow_two, Matrix.mul_apply, ← hdiag, hX00_zero] at h01

/-- **Repaired complex-solutions remark (`main.tex`, lines
993–994):**
When `A` is a *simple* matrix (`∀ j, d j = 1`), if `p(μ) = λ_j` has a solution in `ℍ(λ_j)` for every
eigenvalue `λ_j` of `A` (in particular, whenever `ℍ` is any field extension of `ℚ` satisfying this
fiber condition), then `aeval X p = A` has a solution `X` over `ℍ` directly by Proposition 6.1
(`prop_Drazin_simple`). -/
theorem remark_complex_solutions_repaired {F : Type*} [Field F] {n r : ℕ}
    {A T : Matrix (Fin n) (Fin n) F}
    {g : Fin r → F[X]} {d : Fin r → ℕ}
    (hg : ∀ j, (g j).Monic) (hirr : ∀ j, Irreducible (g j))
    (hd1 : ∀ j, d j = 1)
    (hn : ∑ j : Fin r, d j * (g j).natDegree = n)
    (hT : IsUnit T)
    (hA : A = T⁻¹ * companionJordanFormFin g d hn * T)
    (p : F[X])
    (lam : ∀ _ : Fin r, AlgebraicClosure F)
    (hroot : ∀ j : Fin r, ((g j).map (algebraMap F (AlgebraicClosure F))).IsRoot (lam j))
    (hsol : ∀ j : Fin r,
      ∃ μ : IntermediateField.adjoin F ({lam j} : Set (AlgebraicClosure F)),
        p.eval₂ (algebraMap F (IntermediateField.adjoin F ({lam j} : Set (AlgebraicClosure F)))) μ =
          ⟨lam j, IntermediateField.mem_adjoin_simple_self F (lam j)⟩) :
    ∃ X : Matrix (Fin n) (Fin n) F, aeval X p = A :=
  prop_Drazin_simple hg hirr hd1 hn hT hA p lam hroot hsol

end PostTheoremRemarks

end Papers.arxiv_2205_15682
