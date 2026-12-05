module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Hansen, "Reduced relative quantum
   entropy", arXiv:2209.06118 (v1), https://arxiv.org/abs/2209.06118. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_2209_06118.BlockStructure
public import Papers.arxiv_2209_06118.ReducedEntropy

import PaperLib.InformationTheory.QuantumEntropy.Gibbs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Multivariate Trace Concavity, Hansen–Lieb–Seiringer Interpolation, and Witnesses

This module completes the formalization of Frank Hansen's "Reduced relative quantum entropy"
(`arXiv:2209.06118v1`, `main.tex:161-229`) under standard Lean axioms:

- **Corollary 1 (Lieb–Seiringer multivariate concavity, `main.tex:163-211`)**:
  `concave_re_trace_exp_add_sum_conj_cfc_log` and `concaveOn_re_trace_exp_add_sum_conj_cfc_log`
  establish concavity of
  `A ↦ RCLike.re (NormedSpace.exp (L + ∑ i, (H i)ᴴ * cfc Real.log (A i) * H i)).trace`
  on `k`-tuples of positive definite matrices whenever `∑ i, (H i)ᴴ * H i ≤ 1`.
- **Superadditivity and the GT–Jensen interpolation inequality (`main.tex:215-224`)**:
  when `∑ i, (H i)ᴴ * H i = 1`, positive homogeneity and concavity imply superadditivity
  (`superadditive_re_trace_exp_add_sum_conj_cfc_log`); differentiating `t ↦ φ(1 + t • exp B)`
  at `t = 0⁺` via unitary diagonalization and `Matrix.hasFDerivAt_reTraceExpFun` yields
  `re_trace_exp_add_sum_conj_le` (`\label{GT and Jensen}`) and its real specialization
  `trace_exp_add_sum_conj_le_real`.
- **Specializations and remark bounds (`main.tex:225-229`)**: Golden–Thompson
  (`goldenThompson_re_trace_exp_add_le`), Jensen's trace inequality in operator and scalar-weighted
  forms (`jensen_re_trace_exp_sum_conj_le`, `jensen_re_trace_exp_weighted_le`), and the
  intermediate Golden–Thompson bound (`re_trace_exp_add_sum_conj_le_exp_mul_exp`).
- **Non-vacuity witnesses**: explicit non-commuting `2 × 2` real matrix witnesses
  `nonvacuous_reducedRelativeEntropy_witness` and `nonvacuous_gt_jensen_witness`.

## Main declarations

- `Papers.«arxiv-2209.06118».concave_re_trace_exp_add_sum_conj_cfc_log`
- `Papers.«arxiv-2209.06118».concaveOn_re_trace_exp_add_sum_conj_cfc_log`
- `Papers.«arxiv-2209.06118».superadditive_re_trace_exp_add_sum_conj_cfc_log`
- `Papers.«arxiv-2209.06118».re_trace_exp_add_sum_conj_le`
- `Papers.«arxiv-2209.06118».trace_exp_add_sum_conj_le_real`
- `Papers.«arxiv-2209.06118».goldenThompson_re_trace_exp_add_le`
- `Papers.«arxiv-2209.06118».jensen_re_trace_exp_sum_conj_le`
- `Papers.«arxiv-2209.06118».jensen_re_trace_exp_weighted_le`
- `Papers.«arxiv-2209.06118».re_trace_exp_add_sum_conj_le_exp_mul_exp`
- `Papers.«arxiv-2209.06118».nonvacuous_reducedRelativeEntropy_witness`
- `Papers.«arxiv-2209.06118».nonvacuous_gt_jensen_witness`

## Source correspondence

- `main.tex:163-211` (`\label{Concavity corollary 1}`):
  `concave_re_trace_exp_add_sum_conj_cfc_log`, `concaveOn_re_trace_exp_add_sum_conj_cfc_log`.
- `main.tex:215-224` (`\label{GT and Jensen}`):
  `superadditive_re_trace_exp_add_sum_conj_cfc_log`, `re_trace_exp_add_sum_conj_le`,
  `trace_exp_add_sum_conj_le_real`.
- `main.tex:225-229`: `goldenThompson_re_trace_exp_add_le`, `jensen_re_trace_exp_sum_conj_le`,
  `jensen_re_trace_exp_weighted_le`, `re_trace_exp_add_sum_conj_le_exp_mul_exp`.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_06118

open Filter Matrix NormedSpace Set Topology
open scoped ComplexOrder MatrixOrder

/-! ### Corollary 1: Multivariate Trace Concavity (`main.tex:163-211`) -/

section Corollary1

open scoped Matrix.Norms.L2Operator

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Multivariate trace concavity (convex combination form): for Hermitian `L : Matrix n n 𝕜` and
`H : Fin k → Matrix m n 𝕜` with `∑ i, (H i)ᴴ * H i ≤ 1`, the map
`A ↦ RCLike.re (NormedSpace.exp (L + ∑ i, (H i)ᴴ * cfc Real.log (A i) * H i)).trace`
is concave on `k`-tuples of positive definite matrices. -/
theorem concave_re_trace_exp_add_sum_conj_cfc_log {k : ℕ} {L : Matrix n n 𝕜} (hL : L.IsHermitian)
    {H : Fin k → Matrix m n 𝕜} (hH : ∑ i : Fin k, (H i)ᴴ * H i ≤ 1)
    {A₁ A₂ : Fin k → Matrix m m 𝕜} (hA₁ : ∀ i, (A₁ i).PosDef) (hA₂ : ∀ i, (A₂ i).PosDef)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * RCLike.re (NormedSpace.exp (L + ∑ i : Fin k, (H i)ᴴ * cfc Real.log (A₁ i) * H i)).trace +
        b * RCLike.re
          (NormedSpace.exp (L + ∑ i : Fin k, (H i)ᴴ * cfc Real.log (A₂ i) * H i)).trace ≤
      RCLike.re
        (NormedSpace.exp
          (L + ∑ i : Fin k, (H i)ᴴ * cfc Real.log ((a • A₁ + b • A₂) i) * H i)).trace := by
  rcases k with _ | k
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, ← add_mul, hab, one_mul, le_refl]
  · let _ : NeZero (k + 1) := ⟨Nat.succ_ne_zero k⟩
    have hH_norm : ‖blockCol H‖ ≤ 1 := l2_opNorm_blockCol_le_one hH
    have hL_hat : (blockTopLeft (k := k + 1) L).IsHermitian := blockTopLeft_isHermitian hL
    have hA₁_hat : (Matrix.blockDiagonal A₁).PosDef := posDef_blockDiagonal hA₁
    have hA₂_hat : (Matrix.blockDiagonal A₂).PosDef := posDef_blockDiagonal hA₂
    have hA_comb : ∀ i, ((a • A₁ + b • A₂) i).PosDef :=
      fun i ↦ TauCeti.convex_setOfPred_posDef (hA₁ i) (hA₂ i) ha hb hab
    have hcomb_eq :
        a • Matrix.blockDiagonal A₁ + b • Matrix.blockDiagonal A₂ =
          Matrix.blockDiagonal (a • A₁ + b • A₂) := by
      ext ⟨i₁, o₁⟩ ⟨i₂, o₂⟩
      by_cases ho : o₁ = o₂
      · subst ho
        simp [Matrix.blockDiagonal_apply]
      · simp [Matrix.blockDiagonal_apply, ho]
    have hconc :=
      concave_re_trace_exp_add_conj_cfc_log hH_norm hL_hat hA₁_hat hA₂_hat ha hb hab
    rw [hcomb_eq,
      re_trace_exp_blockTopLeft_add_blockCol_eq L H hA₁,
      re_trace_exp_blockTopLeft_add_blockCol_eq L H hA₂,
      re_trace_exp_blockTopLeft_add_blockCol_eq L H hA_comb] at hconc
    have hconst : a * (((k + 1 - 1 : ℕ) : ℝ) * (Fintype.card n : ℝ)) +
        b * (((k + 1 - 1 : ℕ) : ℝ) * (Fintype.card n : ℝ)) =
        ((k + 1 - 1 : ℕ) : ℝ) * (Fintype.card n : ℝ) := by
      rw [← add_mul, hab, one_mul]
    linarith

/-- Multivariate trace concavity (`ConcaveOn` form): for Hermitian `L` and
`∑ i, (H i)ᴴ * H i ≤ 1`,
`A ↦ RCLike.re (NormedSpace.exp (L + ∑ i, (H i)ᴴ * cfc Real.log (A i) * H i)).trace`
is `ConcaveOn ℝ` on `{A : Fin k → Matrix m m 𝕜 | ∀ i, (A i).PosDef}`. -/
theorem concaveOn_re_trace_exp_add_sum_conj_cfc_log {k : ℕ} {L : Matrix n n 𝕜}
    (hL : L.IsHermitian) {H : Fin k → Matrix m n 𝕜} (hH : ∑ i : Fin k, (H i)ᴴ * H i ≤ 1) :
    ConcaveOn ℝ {A : Fin k → Matrix m m 𝕜 | ∀ i, (A i).PosDef}
      (fun A ↦
        RCLike.re (NormedSpace.exp (L + ∑ i : Fin k, (H i)ᴴ * cfc Real.log (A i) * H i)).trace) :=
  ⟨fun _ hA₁ _ hA₂ _ _ ha hb hab i ↦ TauCeti.convex_setOfPred_posDef (hA₁ i) (hA₂ i) ha hb hab,
    fun _ hA₁ _ hA₂ _ _ ha hb hab ↦
      concave_re_trace_exp_add_sum_conj_cfc_log hL hH hA₁ hA₂ ha hb hab⟩

end Corollary1

/-! ### Superadditivity and the GT–Jensen Interpolation Inequality -/

section Interpolation

open scoped Matrix.Norms.L2Operator

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Superadditivity under unit-sum Kraus weights: when `∑ i, (H i)ᴴ * H i = 1`, the concave
positively homogeneous functional
`φ(A) = Re Tr exp(L + ∑ i, (H i)ᴴ * cfc Real.log (A i) * H i)` satisfies
`φ(A₁) + φ(A₂) ≤ φ(A₁ + A₂)` for tuples of positive definite matrices `A₁, A₂`. -/
theorem superadditive_re_trace_exp_add_sum_conj_cfc_log {k : ℕ} {L : Matrix n n 𝕜}
    (hL : L.IsHermitian) {H : Fin k → Matrix m n 𝕜} (hH : ∑ i : Fin k, (H i)ᴴ * H i = 1)
    {A₁ A₂ : Fin k → Matrix m m 𝕜} (hA₁ : ∀ i, (A₁ i).PosDef) (hA₂ : ∀ i, (A₂ i).PosDef) :
    RCLike.re (NormedSpace.exp (L + ∑ i : Fin k, (H i)ᴴ * cfc Real.log (A₁ i) * H i)).trace +
        RCLike.re
          (NormedSpace.exp (L + ∑ i : Fin k, (H i)ᴴ * cfc Real.log (A₂ i) * H i)).trace ≤
      RCLike.re
        (NormedSpace.exp
          (L + ∑ i : Fin k, (H i)ᴴ * cfc Real.log ((A₁ + A₂) i) * H i)).trace := by
  have hsum_pos : ∀ i, ((A₁ + A₂) i).PosDef := fun i ↦ (hA₁ i).add (hA₂ i)
  have hconc := concave_re_trace_exp_add_sum_conj_cfc_log hL (le_of_eq hH) hA₁ hA₂
    (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have hsmul := re_trace_exp_add_sum_conj_cfc_log_smul L H hH hsum_pos (c := 1 / 2) (by norm_num)
  have hcomb : (1 / 2 : ℝ) • A₁ + (1 / 2 : ℝ) • A₂ = (1 / 2 : ℝ) • (A₁ + A₂) := by
    rw [smul_add]
  rw [hcomb] at hconc
  simp only [Pi.smul_apply] at hconc
  rw [hsmul] at hconc
  linarith

private lemma cfc_eq_sum_smul_single {B : Matrix m m 𝕜} (hB : B.IsHermitian) (f : ℝ → ℝ) :
    cfc f B = ∑ j : m, f (hB.eigenvalues j) •
      ((hB.eigenvectorUnitary : Matrix m m 𝕜) * Matrix.single j j (1 : 𝕜) *
        (hB.eigenvectorUnitary : Matrix m m 𝕜)ᴴ) := by
  rw [hB.cfc_eq f, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  have hdiag :
      Matrix.diagonal (RCLike.ofReal ∘ f ∘ hB.eigenvalues) =
        ∑ j : m, f (hB.eigenvalues j) • Matrix.single j j (1 : 𝕜) := by
    ext p q
    simp only [Matrix.diagonal_apply, Function.comp_apply,
      Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, RCLike.real_smul_eq_coe_mul,
      mul_ite, mul_one, mul_zero]
    by_cases hpq : p = q
    · subst hpq
      simp only [↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ, and_self]
    · simp only [hpq, ↓reduceIte]
      refine (Finset.sum_eq_zero fun j _ ↦ ?_).symm
      split_ifs with hj
      · exact (hpq (hj.1.symm.trans hj.2)).elim
      · rfl
  rw [hdiag, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]
  rfl

private lemma cfc_comp_one_add_mul_exp {B : Matrix m m 𝕜} (hB : B.IsHermitian) (t : ℝ) :
    cfc (fun x : ℝ ↦ Real.log (1 + t * Real.exp x)) B =
      cfc Real.log (1 + t • NormedSpace.exp B) := by
  let _ : NormedAlgebra ℝ (Matrix m m 𝕜) := Matrix.l2OpNormedAlgebraReal
  have h1 : cfc (fun x : ℝ ↦ 1 + t * Real.exp x) B = 1 + t • NormedSpace.exp B := by
    rw [cfc_add _ _ _ (B.finite_real_spectrum.continuousOn _)
        (B.finite_real_spectrum.continuousOn _),
      cfc_const_one ℝ B hB.isSelfAdjoint,
      cfc_const_mul t Real.exp B (B.finite_real_spectrum.continuousOn _), hB.cfc_exp]
  rw [← h1, cfc_comp' Real.log (fun x : ℝ ↦ 1 + t * Real.exp x) B
    ((B.finite_real_spectrum.image _).continuousOn _)
    (B.finite_real_spectrum.continuousOn _) hB.isSelfAdjoint]

private lemma isHermitian_conj_unitary_single {B : Matrix m m 𝕜} (hB : B.IsHermitian) (j : m) :
    ((hB.eigenvectorUnitary : Matrix m m 𝕜) * Matrix.single j j (1 : 𝕜) *
      (hB.eigenvectorUnitary : Matrix m m 𝕜)ᴴ).IsHermitian := by
  have hs : (Matrix.single j j (1 : 𝕜)).IsHermitian := by
    ext p q
    simp [Matrix.conjTranspose_apply, Matrix.single_apply, and_comm]
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hs.eq, Matrix.mul_assoc]

omit [DecidableEq m] [Fintype n] [DecidableEq n] in
private lemma isHermitian_conj_rect {P : Matrix m m 𝕜} (hP : P.IsHermitian) (H : Matrix m n 𝕜) :
    (Hᴴ * P * H).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hP.eq, Matrix.mul_assoc]

/-- Interpolation between the Golden–Thompson and Jensen trace inequalities: for Hermitian
`L : Matrix n n 𝕜`, `H : Fin k → Matrix m n 𝕜` with `∑ i, (H i)ᴴ * H i = 1`, and Hermitian
`B : Fin k → Matrix m m 𝕜`,
`Re Tr exp(L + ∑ i, (H i)ᴴ * B i * H i) ≤ Re Tr(exp L * ∑ i, (H i)ᴴ * exp(B i) * H i)`. -/
theorem re_trace_exp_add_sum_conj_le {k : ℕ} {L : Matrix n n 𝕜} (hL : L.IsHermitian)
    {H : Fin k → Matrix m n 𝕜} (hH : ∑ i : Fin k, (H i)ᴴ * H i = 1)
    {B : Fin k → Matrix m m 𝕜} (hB : ∀ i, (B i).IsHermitian) :
    RCLike.re (NormedSpace.exp (L + ∑ i : Fin k, (H i)ᴴ * B i * H i)).trace ≤
      RCLike.re (NormedSpace.exp L * ∑ i : Fin k, (H i)ᴴ * NormedSpace.exp (B i) * H i).trace := by
  let _ : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal
  let A : Fin k → Matrix m m 𝕜 := fun i ↦ NormedSpace.exp (B i)
  have hA : ∀ i, (A i).PosDef := fun i ↦ (hB i).posDef_exp
  let P : Fin k → m → selfAdjoint (Matrix n n 𝕜) := fun i j ↦
    ⟨(H i)ᴴ * ((hB i).eigenvectorUnitary : Matrix m m 𝕜) * Matrix.single j j (1 : 𝕜) *
        ((hB i).eigenvectorUnitary : Matrix m m 𝕜)ᴴ * H i,
      isHermitian_iff_isSelfAdjoint.mp <| by
        simpa only [Matrix.mul_assoc] using
          isHermitian_conj_rect (isHermitian_conj_unitary_single (hB i) j) (H i)⟩
  let L_sa : selfAdjoint (Matrix n n 𝕜) := ⟨L, isHermitian_iff_isSelfAdjoint.mp hL⟩
  let γ : ℝ → selfAdjoint (Matrix n n 𝕜) := fun t ↦
    L_sa + ∑ i : Fin k, ∑ j : m, Real.log (1 + t * Real.exp ((hB i).eigenvalues j)) • P i j
  let γ' : selfAdjoint (Matrix n n 𝕜) :=
    ∑ i : Fin k, ∑ j : m, Real.exp ((hB i).eigenvalues j) • P i j
  have hγ0 : γ 0 = L_sa := by
    simp [γ]
  have hγ_coe (t : ℝ) :
      (γ t : Matrix n n 𝕜) =
        L + ∑ i : Fin k, (H i)ᴴ * cfc Real.log (1 + t • A i) * H i := by
    simp only [γ, AddSubgroup.coe_add, L_sa]
    congr 1
    rw [show ((∑ i : Fin k, ∑ j : m,
        Real.log (1 + t * Real.exp ((hB i).eigenvalues j)) • P i j :
        selfAdjoint (Matrix n n 𝕜)) : Matrix n n 𝕜) =
        ∑ i : Fin k, ∑ j : m,
          Real.log (1 + t * Real.exp ((hB i).eigenvalues j)) • (P i j : Matrix n n 𝕜) by
      simp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcfc := cfc_eq_sum_smul_single (hB i) (fun x : ℝ ↦ Real.log (1 + t * Real.exp x))
    rw [cfc_comp_one_add_mul_exp (hB i) t] at hcfc
    rw [hcfc, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [P, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  have hγ'_coe :
      (γ' : Matrix n n 𝕜) = ∑ i : Fin k, (H i)ᴴ * A i * H i := by
    have hcoe :
        (γ' : Matrix n n 𝕜) =
          ∑ i : Fin k, ∑ j : m, Real.exp ((hB i).eigenvalues j) • (P i j : Matrix n n 𝕜) := by
      simp [γ']
    rw [hcoe]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcfc := cfc_eq_sum_smul_single (hB i) Real.exp
    rw [(hB i).cfc_exp] at hcfc
    change _ = (H i)ᴴ * NormedSpace.exp (B i) * H i
    rw [hcfc, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [P, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  have hγ_deriv : HasDerivAt γ γ' 0 := by
    refine (HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ ?_).const_add L_sa
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 + t * Real.exp ((hB i).eigenvalues j))
        (Real.exp ((hB i).eigenvalues j)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (Real.exp ((hB i).eigenvalues j))).const_add 1
    have hlog : HasDerivAt
        (fun t : ℝ ↦ Real.log (1 + t * Real.exp ((hB i).eigenvalues j)))
        (Real.exp ((hB i).eigenvalues j)) 0 := by
      simpa using hlin.log (by simp)
    exact hlog.smul_const (P i j)
  have hcomp : HasDerivAt (fun t : ℝ ↦ Matrix.reTraceExpFun (γ t))
      (Matrix.reTraceExpGradCLM L_sa γ') 0 := by
    have hfd := Matrix.hasFDerivAt_reTraceExpFun L_sa
    rw [← hγ0] at hfd ⊢
    exact hfd.comp_hasDerivAt 0 hγ_deriv
  have htend := hcomp.tendsto_slope_zero_right
  have hbound : ∀ t ∈ Set.Ioi (0 : ℝ),
      RCLike.re (NormedSpace.exp (L + ∑ i : Fin k, (H i)ᴴ * B i * H i)).trace ≤
        t⁻¹ • (Matrix.reTraceExpFun (γ (0 + t)) - Matrix.reTraceExpFun (γ 0)) := by
    intro t ht
    have ht_pos : (0 : ℝ) < t := ht
    have htA : ∀ i, (t • A i).PosDef := fun i ↦ (hA i).smul ht_pos
    have hone : ∀ _ : Fin k, (1 : Matrix m m 𝕜).PosDef := fun _ ↦ PosDef.one
    have hsup := superadditive_re_trace_exp_add_sum_conj_cfc_log hL hH hone htA
    simp only [Pi.add_apply] at hsup
    have hsmul := re_trace_exp_add_sum_conj_cfc_log_smul L H hH hA ht_pos
    have h1 : (∑ i : Fin k, (H i)ᴴ * cfc Real.log (1 : Matrix m m 𝕜) * H i) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hlog1 : cfc Real.log (1 : Matrix m m 𝕜) = 0 := by
        let _ : NormedAlgebra ℝ (Matrix m m 𝕜) := Matrix.l2OpNormedAlgebraReal
        simpa only [NormedSpace.exp_zero] using
          (isHermitian_zero : (0 : Matrix m m 𝕜).IsHermitian).cfc_log_exp
      rw [hlog1, Matrix.mul_zero, Matrix.zero_mul]
    have hB_eq :
        (∑ i : Fin k, (H i)ᴴ * cfc Real.log (A i) * H i) =
          ∑ i : Fin k, (H i)ᴴ * B i * H i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [A]
      rw [(hB i).cfc_log_exp]
    rw [h1, add_zero, hsmul, hB_eq] at hsup
    have hγt_re : Matrix.reTraceExpFun (γ (0 + t)) =
        RCLike.re (NormedSpace.exp
          (L + ∑ i : Fin k, (H i)ᴴ * cfc Real.log (1 + t • A i) * H i)).trace := by
      rw [zero_add, Matrix.reTraceExpFun_apply, hγ_coe]
    have hγ0_re : Matrix.reTraceExpFun (γ 0) = RCLike.re (NormedSpace.exp L).trace := by
      rw [hγ0, Matrix.reTraceExpFun_apply]
    rw [hγt_re, hγ0_re, smul_eq_mul]
    have hdiff : t * RCLike.re (NormedSpace.exp (L + ∑ i : Fin k, (H i)ᴴ * B i * H i)).trace ≤
        RCLike.re (NormedSpace.exp
          (L + ∑ i : Fin k, (H i)ᴴ * cfc Real.log (1 + t • A i) * H i)).trace -
        RCLike.re (NormedSpace.exp L).trace := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hdiff (inv_pos.mpr ht_pos).le
    rw [← mul_assoc, inv_mul_cancel₀ ht_pos.ne', one_mul] at hmul
    exact hmul
  have hle : RCLike.re (NormedSpace.exp (L + ∑ i : Fin k, (H i)ᴴ * B i * H i)).trace ≤
      Matrix.reTraceExpGradCLM L_sa γ' :=
    ge_of_tendsto htend (eventually_nhdsWithin_iff.mpr (Eventually.of_forall hbound))
  rw [Matrix.reTraceExpGradCLM_apply, hγ'_coe] at hle
  exact hle

/-- Real specialization of `re_trace_exp_add_sum_conj_le` without `RCLike.re`. -/
theorem trace_exp_add_sum_conj_le_real {k : ℕ} {L : Matrix n n ℝ} (hL : L.IsSymm)
    {H : Fin k → Matrix m n ℝ} (hH : ∑ i : Fin k, (H i)ᵀ * H i = 1)
    {B : Fin k → Matrix m m ℝ} (hB : ∀ i, (B i).IsSymm) :
    (NormedSpace.exp (L + ∑ i : Fin k, (H i)ᵀ * B i * H i)).trace ≤
      (NormedSpace.exp L * ∑ i : Fin k, (H i)ᵀ * NormedSpace.exp (B i) * H i).trace := by
  have hL' : L.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hL
  have hH' : ∑ i : Fin k, (H i)ᴴ * H i = 1 := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hH
  have hB' : ∀ i, (B i).IsHermitian := fun i ↦ Matrix.isHermitian_iff_isSymm.mpr (hB i)
  have h := re_trace_exp_add_sum_conj_le hL' hH' hB'
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.re_to_real] using h

end Interpolation

/-! ### Specializations and Remark Bounds -/

section Specializations

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Golden–Thompson trace inequality: specialization of `re_trace_exp_add_sum_conj_le` at
`k = 1`, `m = n`, and `H 0 = 1`. -/
theorem goldenThompson_re_trace_exp_add_le {L B : Matrix n n 𝕜} (hL : L.IsHermitian)
    (hB : B.IsHermitian) :
    RCLike.re (NormedSpace.exp (L + B)).trace ≤
      RCLike.re (NormedSpace.exp L * NormedSpace.exp B).trace := by
  have h := re_trace_exp_add_sum_conj_le hL (k := 1)
    (H := fun _ ↦ (1 : Matrix n n 𝕜)) (by simp) (B := fun _ ↦ B) (fun _ ↦ hB)
  simpa only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, conjTranspose_one,
    Matrix.one_mul, Matrix.mul_one] using h

/-- Jensen's trace inequality in several variables: specialization of
`re_trace_exp_add_sum_conj_le` at `L = 0`. -/
theorem jensen_re_trace_exp_sum_conj_le {k : ℕ} {H : Fin k → Matrix m n 𝕜}
    (hH : ∑ i : Fin k, (H i)ᴴ * H i = 1) {B : Fin k → Matrix m m 𝕜}
    (hB : ∀ i, (B i).IsHermitian) :
    RCLike.re (NormedSpace.exp (∑ i : Fin k, (H i)ᴴ * B i * H i)).trace ≤
      RCLike.re (∑ i : Fin k, (H i)ᴴ * NormedSpace.exp (B i) * H i).trace := by
  have h := re_trace_exp_add_sum_conj_le (L := (0 : Matrix n n 𝕜)) isHermitian_zero hH hB
  simpa only [zero_add, NormedSpace.exp_zero, Matrix.one_mul] using h

/-- Scalar-weighted Jensen trace inequality: specialization of `jensen_re_trace_exp_sum_conj_le`
to `H i = √(w i) • 1` for nonnegative weights `w i` summing to `1`. -/
theorem jensen_re_trace_exp_weighted_le {k : ℕ} {w : Fin k → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hw_sum : ∑ i, w i = 1) {B : Fin k → Matrix n n 𝕜} (hB : ∀ i, (B i).IsHermitian) :
    RCLike.re (NormedSpace.exp (∑ i : Fin k, w i • B i)).trace ≤
      RCLike.re (∑ i : Fin k, w i • NormedSpace.exp (B i)).trace := by
  let H : Fin k → Matrix n n 𝕜 := fun i ↦ Real.sqrt (w i) • (1 : Matrix n n 𝕜)
  have hconj (i : Fin k) (X : Matrix n n 𝕜) : (H i)ᴴ * X * H i = w i • X := by
    dsimp only [H]
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, star_trivial, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul, Real.mul_self_sqrt (hw i)]
  have hH : ∑ i : Fin k, (H i)ᴴ * H i = 1 := by
    have hsq (i : Fin k) : (H i)ᴴ * H i = w i • (1 : Matrix n n 𝕜) := by
      simpa only [Matrix.mul_one] using hconj i 1
    simp_rw [hsq, ← Finset.sum_smul, hw_sum, one_smul]
  have h := jensen_re_trace_exp_sum_conj_le hH hB
  simpa only [hconj] using h

omit [DecidableEq m] in
/-- Intermediate Golden–Thompson bound: applying Golden–Thompson directly to
`L + ∑ i, (H i)ᴴ * B i * H i` gives `Re Tr exp(L + ∑ Hᵢᴴ Bᵢ Hᵢ) ≤ Re Tr(exp L * exp(∑ Hᵢᴴ Bᵢ Hᵢ))`,
which as shown in `not_re_trace_exp_mul_exp_sum_le` does not imply `re_trace_exp_add_sum_conj_le`.
-/
theorem re_trace_exp_add_sum_conj_le_exp_mul_exp {k : ℕ} {L : Matrix n n 𝕜}
    (hL : L.IsHermitian) (H : Fin k → Matrix m n 𝕜) {B : Fin k → Matrix m m 𝕜}
    (hB : ∀ i, (B i).IsHermitian) :
    RCLike.re (NormedSpace.exp (L + ∑ i : Fin k, (H i)ᴴ * B i * H i)).trace ≤
      RCLike.re (NormedSpace.exp L *
        NormedSpace.exp (∑ i : Fin k, (H i)ᴴ * B i * H i)).trace := by
  refine goldenThompson_re_trace_exp_add_le hL ?_
  rw [Matrix.IsHermitian, conjTranspose_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    (hB i).eq, Matrix.mul_assoc]

end Specializations

/-! ### Non-Vacuity and Sanity Witnesses (`Fin 2`) -/

section Witnesses

open scoped Matrix.Norms.L2Operator

private lemma isHermitian_two_by_two_symm (a b c : ℝ) :
    (Matrix.of fun i j : Fin 2 ↦ if i = j then (if i = 0 then a else c) else b).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma posDef_two_by_two_of_symm_diag_off (a b c : ℝ) (ha : |b| < a) (hc : |b| < c) :
    (Matrix.of fun i j : Fin 2 ↦ if i = j then (if i = 0 then a else c) else b).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_two_by_two_symm a b c) fun x hx ↦ ?_
  have hsum : star x ⬝ᵥ
      (Matrix.of fun i j : Fin 2 ↦ if i = j then (if i = 0 then a else c) else b) *ᵥ x =
      a * x 0 ^ 2 + 2 * b * x 0 * x 1 + c * x 1 ^ 2 := by
    simp [dotProduct, mulVec, Fin.sum_univ_two]
    ring
  rw [hsum]
  have hab_pos : 0 < a - |b| := sub_pos.mpr ha
  have hcb_pos : 0 < c - |b| := sub_pos.mpr hc
  have hsq : |b| * (x 0 ^ 2 + x 1 ^ 2) + 2 * b * x 0 * x 1 ≥ 0 := by
    rcases le_total 0 b with hb | hb
    · rw [abs_of_nonneg hb]
      nlinarith [sq_nonneg (x 0 + x 1)]
    · rw [abs_of_nonpos hb]
      nlinarith [sq_nonneg (x 0 - x 1)]
  have hxne : 0 < x 0 ^ 2 + x 1 ^ 2 := by
    by_contra h0
    have hle : x 0 ^ 2 + x 1 ^ 2 ≤ 0 := not_lt.mp h0
    have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    exact hx (funext fun i ↦ by fin_cases i <;> assumption)
  have hmin : 0 < min (a - |b|) (c - |b|) := lt_min hab_pos hcb_pos
  have hcore : min (a - |b|) (c - |b|) * (x 0 ^ 2 + x 1 ^ 2) ≤
      (a - |b|) * x 0 ^ 2 + (c - |b|) * x 1 ^ 2 := by
    nlinarith [min_le_left (a - |b|) (c - |b|), min_le_right (a - |b|) (c - |b|),
      sq_nonneg (x 0), sq_nonneg (x 1)]
  have hpos_diff : 0 < min (a - |b|) (c - |b|) * (x 0 ^ 2 + x 1 ^ 2) := mul_pos hmin hxne
  linarith

/-- Non-vacuity witness for joint convexity of reduced relative quantum entropy: explicit
non-commuting `2 × 2` real positive definite matrices `A₁, A₂, B₁, B₂` and strict non-zero
contraction `H` (`‖H‖ ≤ 1`, `H ≠ 0`, `H * Hᴴ ≠ 1`) satisfying
`jointConvex_reducedRelativeEntropy`. -/
theorem nonvacuous_reducedRelativeEntropy_witness :
    ∃ (H A₁ A₂ B₁ B₂ : Matrix (Fin 2) (Fin 2) ℝ),
      ‖H‖ ≤ 1 ∧ H ≠ 0 ∧ H * Hᴴ ≠ 1 ∧
      A₁.PosDef ∧ A₂.PosDef ∧ A₁ * A₂ ≠ A₂ * A₁ ∧
      B₁.PosDef ∧ B₂.PosDef ∧ B₁ * B₂ ≠ B₂ * B₁ ∧
      reducedRelativeEntropy H ((1 / 2 : ℝ) • A₁ + (1 / 2 : ℝ) • A₂)
          ((1 / 2 : ℝ) • B₁ + (1 / 2 : ℝ) • B₂) ≤
        (1 / 2 : ℝ) * reducedRelativeEntropy H A₁ B₁ +
          (1 / 2 : ℝ) * reducedRelativeEntropy H A₂ B₂ := by
  let H : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then (1 / 2 : ℝ) else 0
  let A₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then 2 else 1
  let A₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦ if i = j then 2 else 1
  let B₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then 3 else 1
  let B₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦ if i = j then 3 else 1
  have hH_norm : ‖H‖ ≤ 1 := by
    rw [← conjTranspose_mul_self_le_one_iff_l2_opNorm_le_one, Matrix.le_iff]
    have hdiff : 1 - Hᴴ * H = Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then 1 else (3 / 4 : ℝ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [H, Matrix.mul_apply]; norm_num
    rw [hdiff]
    exact PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hH_ne : H ≠ 0 := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1
    norm_num [H] at h01
  have hHH_ne : H * Hᴴ ≠ 1 := fun h ↦ by
    have h11 := congrFun (congrFun h 1) 1
    simp [H, Matrix.mul_apply] at h11
  have hA₁ : A₁.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hA₂ : A₂.PosDef := by
    simpa [A₂] using posDef_two_by_two_of_symm_diag_off 2 1 2 (by norm_num) (by norm_num)
  have hA_nc : A₁ * A₂ ≠ A₂ * A₁ := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1
    simp [A₁, A₂, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have hB₁ : B₁.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hB₂ : B₂.PosDef := by
    simpa [B₂] using posDef_two_by_two_of_symm_diag_off 3 1 3 (by norm_num) (by norm_num)
  have hB_nc : B₁ * B₂ ≠ B₂ * B₁ := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1
    simp [B₁, B₂, Matrix.mul_apply, Fin.sum_univ_two] at h01
  exact ⟨H, A₁, A₂, B₁, B₂, hH_norm, hH_ne, hHH_ne, hA₁, hA₂, hA_nc, hB₁, hB₂, hB_nc,
    jointConvex_reducedRelativeEntropy hH_norm hA₁ hA₂ hB₁ hB₂
      (by norm_num) (by norm_num) (by norm_num)⟩

/-- Non-vacuity witness for the trace-exponential interpolation inequality
(`re_trace_exp_add_sum_conj_le`): explicit non-commuting `2 × 2` real symmetric matrices `L`,
`B₀, B₁`, and orthogonal projections `H₀, H₁` satisfying `H₀ᴴ H₀ + H₁ᴴ H₁ = 1`,
`B₀ * B₁ ≠ B₁ * B₀`, and
`L * (H₀ᴴ B₀ H₀ + H₁ᴴ B₁ H₁) ≠ (H₀ᴴ B₀ H₀ + H₁ᴴ B₁ H₁) * L`. -/
theorem nonvacuous_gt_jensen_witness :
    ∃ (L : Matrix (Fin 2) (Fin 2) ℝ) (B H : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
      L.IsSymm ∧ (∀ i, (B i).IsSymm) ∧ ∑ i, (H i)ᴴ * H i = 1 ∧
      B 0 * B 1 ≠ B 1 * B 0 ∧
      L * (∑ i, (H i)ᴴ * B i * H i) ≠ (∑ i, (H i)ᴴ * B i * H i) * L ∧
      RCLike.re (NormedSpace.exp (L + ∑ i, (H i)ᴴ * B i * H i)).trace ≤
        RCLike.re (NormedSpace.exp L * ∑ i, (H i)ᴴ * NormedSpace.exp (B i) * H i).trace := by
  let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then 1 else 0
  let B₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then 2 else 1
  let B₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦ if i = j then 2 else 1
  let B : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun i ↦ if i = 0 then B₀ else B₁
  let H₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ : Fin 2 ↦ (1 / 2 : ℝ)
  let H₁ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ if i = j then (1 / 2 : ℝ) else -(1 / 2 : ℝ)
  let H : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun i ↦ if i = 0 then H₀ else H₁
  have hL : L.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [L]
  have hB : ∀ i, (B i).IsSymm := fun i ↦ by
    fin_cases i <;> ext p q <;> fin_cases p <;> fin_cases q <;> simp [B, B₀, B₁]
  have hH : ∑ i, (H i)ᴴ * H i = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [H, H₀, H₁, Fin.sum_univ_two, Matrix.mul_apply, Function.swap] <;> norm_num
  have hB_nc : B 0 * B 1 ≠ B 1 * B 0 := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1
    simp [B, B₀, B₁, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have hL_nc : L * (∑ i, (H i)ᴴ * B i * H i) ≠ (∑ i, (H i)ᴴ * B i * H i) * L := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1
    simp [L, B, B₀, B₁, H, H₀, H₁, Fin.sum_univ_two, Matrix.mul_apply, Function.swap] at h01
    norm_num at h01
  exact ⟨L, B, H, hL, hB, hH, hB_nc, hL_nc,
    re_trace_exp_add_sum_conj_le (Matrix.isHermitian_iff_isSymm.mpr hL) hH
      (fun i ↦ Matrix.isHermitian_iff_isSymm.mpr (hB i))⟩

end Witnesses

end Papers.arxiv_2209_06118

end
