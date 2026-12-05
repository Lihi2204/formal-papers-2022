module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam W. Marcus, "Finite Free Point
   Processes", arXiv:2205.00495 (v1), https://arxiv.org/abs/2205.00495. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SignedPermutation.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Analysis.Matrix.MeasurableSpace

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Probability.IdentDistribIndep

/-!
# Preliminaries: Signed Permutation Ensembles, Expected Polynomials, and Classical RMT Drifts

This module develops the foundational infrastructure for the finite free point processes studied in
Adam W. Marcus, *Finite Free Point Processes* (`arXiv:2205.00495v1`), under standard Lean axioms:

1. **Signed permutation matrices (`signedPermMatrix`, `spmSet`)**: faithful matrix representation
   of the hyperoctahedral group `SignedPerm n` as $n \times n$ orthogonal $\{0, \pm 1\}$-matrices,
   closure under multiplication and transposition, exact cardinality $2^n n!$, and intrinsic
   characterization $Q \in \mathcal{SPM}_n \iff Q_{ij} \in \{-1, 0, 1\} \land Q Q^{\mathsf{T}} = I$.
2. **Random matrix symmetries and standing ensemble (`IsSPMBiInvariant`, `IsSPMConjInvariant`,
   `IsSymmetricUnitVarMatrix`)**: $\mathcal{SPM}$-bi-invariance, $\mathcal{SPM}$-conjugation
   invariance, moment/integrability closure for polynomial expressions in matrix entries, proof that
   the standing i.i.d. symmetric unit-variance ensemble $X_{m,n}$ is $\mathcal{SPM}$-bi-invariant
   and $X_{n,n} + X_{n,n}^{\mathsf{T}}$ is $\mathcal{SPM}$-conjugation-invariant, and concrete
   Rademacher realizations on finite, pair, and countable infinite-product probability spaces.
3. **Coefficientwise expected polynomials (`expectPoly`, `expectMvPoly`)**: Bochner integration of
   univariate and multivariate random polynomials of finitely supported expected coefficients, with
   evaluation, linearity, scalar/constant rules, and `IdentDistrib` invariance.
4. **Classical RMT drift vector fields and nodal logarithmic second-derivative identity
   (`hermiteDrift`, `laguerreDrift`, `jacobiDrift`, `nodalPoly`)**: drift terms of the Hermite
   (Dyson), Laguerre (Wishart), and Jacobi eigenvalue SDEs and the root-evolution identity
   $p''(\lambda_i) / p'(\lambda_i) = \sum_{j \neq i} 2 / (\lambda_i - \lambda_j)$ for distinct
   roots.

## Main declarations

- `Papers.arxiv_2205_00495.signedPermMatrix`, `Papers.arxiv_2205_00495.spmSet`,
  `Papers.arxiv_2205_00495.card_spmSet`, `Papers.arxiv_2205_00495.mem_spmSet_iff`
- `Papers.arxiv_2205_00495.IsSPMBiInvariant`, `Papers.arxiv_2205_00495.IsSPMConjInvariant`,
  `Papers.arxiv_2205_00495.IsSymmetricUnitVarMatrix`,
  `Papers.arxiv_2205_00495.integrable_mvPolynomial_eval`,
  `Papers.arxiv_2205_00495.IsSymmetricUnitVarMatrix.isSPMBiInvariant`,
  `Papers.arxiv_2205_00495.IsSymmetricUnitVarMatrix.add_transpose_isSPMConjInvariant`
- `Papers.arxiv_2205_00495.rademacherMeasure`, `Papers.arxiv_2205_00495.rademacherMatrix`,
  `Papers.arxiv_2205_00495.rademacherPairMeasure`,
  `Papers.arxiv_2205_00495.rademacherSeqMeasure`
- `Papers.arxiv_2205_00495.expectPoly`, `Papers.arxiv_2205_00495.expectMvPoly`
- `Papers.arxiv_2205_00495.hermiteDrift`, `Papers.arxiv_2205_00495.laguerreDrift`,
  `Papers.arxiv_2205_00495.jacobiDrift`, `Papers.arxiv_2205_00495.nodalPoly`,
  `Papers.arxiv_2205_00495.eval_second_derivative_div_derivative_nodalPoly`

## Source correspondence

Corresponds to `main.super.tex` (`arXiv:2205.00495v1`):
- `\label{sec:prelims}`: `signedPermMatrix`, `spmSet`, `IsSPMBiInvariant`, `IsSPMConjInvariant`,
  `IsSymmetricUnitVarMatrix`, `expectPoly`, `expectMvPoly`.
- `\label{sec:RMT}`, `\label{eq:jacobi_SDE}`:
  `hermiteDrift`, `laguerreDrift`, `jacobiDrift`.
- `\label{eq:deriv_trick}`: `nodalPoly`, `eval_derivative_nodalPoly_ne_zero`,
  `eval_second_derivative_div_derivative_nodalPoly`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_00495

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix Polynomial

/-! ### 1. Signed Permutation Matrices ($\mathcal{SPM}_n$) -/

section SignedPermMatrices

/-- The $n \times n$ real signed permutation matrix associated to `g : SignedPerm n`, whose column
`j` has entry `±1` (`-1` when `g.sign j = true`, `1` when `g.sign j = false`) in row `g.perm j` and
`0` elsewhere. -/
def signedPermMatrix {n : ℕ} (g : SignedPerm n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ (if g.sign j then (-1 : ℝ) else 1) * if g.perm j = i then 1 else 0

/-- Definitional unfolding of `signedPermMatrix`. -/
theorem signedPermMatrix_def {n : ℕ} (g : SignedPerm n) :
    signedPermMatrix g =
      Matrix.of fun i j ↦ (if g.sign j then (-1 : ℝ) else 1) * if g.perm j = i then 1 else 0 := rfl

/-- Entrywise evaluation of `signedPermMatrix g`. -/
@[simp, grind =]
theorem signedPermMatrix_apply {n : ℕ} (g : SignedPerm n) (i j : Fin n) :
    signedPermMatrix g i j =
      (if g.sign j then (-1 : ℝ) else 1) * if g.perm j = i then 1 else 0 := rfl

/-- The identity signed permutation maps to the $n \times n$ identity matrix. -/
@[simp]
theorem signedPermMatrix_one {n : ℕ} :
    signedPermMatrix (1 : SignedPerm n) = (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext i j; simp [signedPermMatrix_apply, Matrix.one_apply, eq_comm]

/-- `signedPermMatrix` is a multiplicative homomorphism from `SignedPerm n` to $n \times n$ real
matrices. -/
theorem signedPermMatrix_mul {n : ℕ} (a b : SignedPerm n) :
    signedPermMatrix (a * b) = signedPermMatrix a * signedPermMatrix b := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (b.perm j)]
  · simp only [signedPermMatrix_apply, SignedPerm.mul_perm, Equiv.Perm.mul_apply,
      SignedPerm.mul_sign, ↓reduceIte, mul_one]
    by_cases hp : a.perm (b.perm j) = i <;>
      by_cases ha : a.sign (b.perm j) = true <;>
      by_cases hb : b.sign j = true <;>
      simp [hp, ha, hb]
  · intro k _ hk; simp [signedPermMatrix_apply, hk.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The transpose of `signedPermMatrix g` equals `signedPermMatrix g⁻¹`. -/
theorem signedPermMatrix_transpose {n : ℕ} (g : SignedPerm n) :
    (signedPermMatrix g)ᵀ = signedPermMatrix g⁻¹ := by
  ext i j
  simp only [Matrix.transpose_apply, signedPermMatrix_apply, SignedPerm.inv_perm,
    SignedPerm.inv_sign]
  by_cases h : g.perm i = j
  · subst h; simp
  · have h' : g.perm.symm j ≠ i := fun h0 ↦ h (by rw [← h0, Equiv.apply_symm_apply])
    simp [h, h']

/-- Right orthogonality `signedPermMatrix g * (signedPermMatrix g)ᵀ = 1`. -/
@[simp]
theorem signedPermMatrix_mul_transpose {n : ℕ} (g : SignedPerm n) :
    signedPermMatrix g * (signedPermMatrix g)ᵀ = 1 := by
  rw [signedPermMatrix_transpose, ← signedPermMatrix_mul, mul_inv_cancel, signedPermMatrix_one]

/-- Left orthogonality `(signedPermMatrix g)ᵀ * signedPermMatrix g = 1`. -/
@[simp]
theorem transpose_mul_signedPermMatrix {n : ℕ} (g : SignedPerm n) :
    (signedPermMatrix g)ᵀ * signedPermMatrix g = 1 := by
  rw [signedPermMatrix_transpose, ← signedPermMatrix_mul, inv_mul_cancel, signedPermMatrix_one]

/-- `signedPermMatrix` is injective on `SignedPerm n`. -/
theorem signedPermMatrix_injective {n : ℕ} :
    Function.Injective (signedPermMatrix (n := n)) := by
  intro a b hab
  have hperm : a.perm = b.perm := by
    apply Equiv.Perm.ext; intro j
    have hentry := congr_fun (congr_fun hab (a.perm j)) j
    simp only [signedPermMatrix_apply, ↓reduceIte, mul_one] at hentry
    by_cases hbj : b.perm j = a.perm j
    · exact hbj.symm
    · simp only [hbj, ↓reduceIte, mul_zero] at hentry
      split_ifs at hentry <;> norm_num at hentry
  refine SignedPerm.ext hperm (funext fun j ↦ ?_)
  have hentry := congr_fun (congr_fun hab (a.perm j)) j
  simp only [signedPermMatrix_apply, hperm, ↓reduceIte, mul_one] at hentry
  by_cases ha : a.sign j = true <;> by_cases hb : b.sign j = true
  · rw [ha, hb]
  · simp [ha, hb] at hentry; norm_num at hentry
  · simp [ha, hb] at hentry; norm_num at hentry
  · simp [ha, hb]

/-- The set $\mathcal{SPM}_n \subseteq \mathcal{M}_{n,n}(\mathbb{R})$ of $n \times n$ real signed
permutation matrices. -/
def spmSet (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  Set.range (signedPermMatrix (n := n))

/-- Definitional unfolding of `spmSet`. -/
theorem spmSet_def (n : ℕ) : spmSet n = Set.range (signedPermMatrix (n := n)) := rfl

/-- The identity matrix belongs to `spmSet n`. -/
theorem one_mem_spmSet {n : ℕ} : (1 : Matrix (Fin n) (Fin n) ℝ) ∈ spmSet n :=
  ⟨1, signedPermMatrix_one⟩

/-- `spmSet n` is closed under matrix multiplication. -/
theorem mul_mem_spmSet {n : ℕ} {P Q : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ spmSet n) (hQ : Q ∈ spmSet n) : P * Q ∈ spmSet n := by
  rcases hP with ⟨a, rfl⟩; rcases hQ with ⟨b, rfl⟩; exact ⟨a * b, signedPermMatrix_mul a b⟩

/-- `spmSet n` is closed under matrix transposition. -/
theorem transpose_mem_spmSet {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ spmSet n) : Qᵀ ∈ spmSet n := by
  rcases hQ with ⟨g, rfl⟩; exact ⟨g⁻¹, (signedPermMatrix_transpose g).symm⟩

/-- Every $Q \in \mathcal{SPM}_n$ satisfies $Q Q^{\mathsf{T}} = I_n$. -/
theorem mul_transpose_of_mem_spmSet {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ spmSet n) : Q * Qᵀ = 1 := by
  rcases hQ with ⟨g, rfl⟩; exact signedPermMatrix_mul_transpose g

/-- Every $Q \in \mathcal{SPM}_n$ satisfies $Q^{\mathsf{T}} Q = I_n$. -/
theorem transpose_mul_of_mem_spmSet {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ spmSet n) : Qᵀ * Q = 1 := by
  rcases hQ with ⟨g, rfl⟩; exact transpose_mul_signedPermMatrix g

/-- `spmSet n` is a finite set. -/
theorem finite_spmSet (n : ℕ) : (spmSet n).Finite := Set.finite_range _

/-- Exact cardinality $|\mathcal{SPM}_n| = 2^n n!$. -/
theorem card_spmSet (n : ℕ) : Nat.card (spmSet n) = 2 ^ n * n.factorial := by
  rw [spmSet_def, Nat.card_range_of_injective signedPermMatrix_injective,
    Nat.card_eq_fintype_card, SignedPerm.card_eq]

/-- Intrinsic characterization of signed permutation matrices: an $n \times n$ real matrix belongs
to $\mathcal{SPM}_n$ if and only if all of its entries lie in $\{-1, 0, 1\}$ and $Q Q^{\mathsf{T}} =
I_n$. -/
theorem mem_spmSet_iff {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} :
    Q ∈ spmSet n ↔
      (∀ i j : Fin n, Q i j = -1 ∨ Q i j = 0 ∨ Q i j = 1) ∧ Q * Qᵀ = 1 := by
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨fun i j ↦ ?_, signedPermMatrix_mul_transpose g⟩
    simp only [signedPermMatrix_apply]; cases g.sign j <;> split_ifs <;> simp
  · rintro ⟨hentries, horth⟩
    have htrans : Qᵀ * Q = 1 := mul_eq_one_comm.mp horth
    have hsq : ∀ i j : Fin n, (Q i j) ^ 2 = if Q i j = 0 then 0 else 1 := fun i j ↦ by
      rcases hentries i j with h | h | h <;> simp [h]
    have hcol_ex : ∀ j : Fin n, ∃! i : Fin n, Q i j ≠ 0 := by
      intro j
      have hsum : ∑ i : Fin n, (Q i j) ^ 2 = 1 := by
        have hdiag := congr_fun (congr_fun htrans j) j
        simpa [Matrix.mul_apply, Matrix.transpose_apply, sq] using hdiag
      have hne_all : ¬ ∀ i : Fin n, Q i j = 0 := fun hall ↦ by simp [hall] at hsum
      obtain ⟨i₀, hi₀⟩ := not_forall.mp hne_all
      refine ⟨i₀, hi₀, fun i₁ hi₁ ↦ ?_⟩
      by_contra hne
      have hle := Finset.add_le_sum (fun i _ ↦ sq_nonneg (Q i j)) (Finset.mem_univ i₀)
        (Finset.mem_univ i₁) (Ne.symm hne)
      rw [hsq i₀ j, hsq i₁ j, ite_eq_right hi₀, ite_eq_right hi₁, hsum] at hle
      linarith
    have hrow_uniq : ∀ {i j₁ j₂ : Fin n}, Q i j₁ ≠ 0 → Q i j₂ ≠ 0 → j₁ = j₂ := by
      intro i j₁ j₂ hj₁ hj₂; by_contra hne
      have hsum : ∑ j : Fin n, (Q i j) ^ 2 = 1 := by
        have hdiag := congr_fun (congr_fun horth i) i
        simpa [Matrix.mul_apply, Matrix.transpose_apply, sq] using hdiag
      have hle := Finset.add_le_sum (fun j _ ↦ sq_nonneg (Q i j)) (Finset.mem_univ j₁)
        (Finset.mem_univ j₂) hne
      rw [hsq i j₁, hsq i j₂, ite_eq_right hj₁, ite_eq_right hj₂, hsum] at hle
      linarith
    classical
    let pFun : Fin n → Fin n := fun j ↦ (hcol_ex j).choose
    have hp_spec : ∀ j : Fin n, Q (pFun j) j ≠ 0 := fun j ↦ (hcol_ex j).choose_spec.1
    have hp_uniq : ∀ (i j : Fin n), Q i j ≠ 0 → i = pFun j :=
      fun i j hij ↦ (hcol_ex j).choose_spec.2 i hij
    have hp_inj : Function.Injective pFun := fun j₁ j₂ h ↦ hrow_uniq (hp_spec j₁) (h ▸ hp_spec j₂)
    let perm : Equiv.Perm (Fin n) :=
      Equiv.ofBijective pFun (Finite.injective_iff_bijective.mp hp_inj)
    let sign : Fin n → Bool := fun j ↦ decide (Q (perm j) j = -1)
    refine ⟨⟨perm, sign⟩, ?_⟩
    ext i j; simp only [signedPermMatrix_apply]
    have hperm_j : perm j = pFun j := rfl
    by_cases hij : perm j = i
    · subst hij
      rcases hentries (perm j) j with h | h | h
      · simp [sign, h]
      · exact absurd h (hp_spec j)
      · simp only [sign, h, ↓reduceIte, mul_one, decide_eq_true_eq]
        split_ifs with h1 <;> [norm_num at h1; rfl]
    · have hz : Q i j = 0 := by
        by_contra hnz; exact hij ((hp_uniq i j hnz).trans hperm_j.symm).symm
      simp [hij, hz]

end SignedPermMatrices

/-! ### 2. Random Matrix Invariance, Standing Ensemble, and Rademacher Realizations -/

section RandomMatrixInvariance

private theorem measurable_matrix_mul_left {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℝ) :
    Measurable fun B : Matrix (Fin m) (Fin n) ℝ ↦ A * B := by
  refine Measurable.of_eval_matrix _ fun i j ↦ ?_; simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun k _ ↦ measurable_const.mul Matrix.measurable_apply

private theorem measurable_matrix_transpose {m n : ℕ} :
    Measurable fun A : Matrix (Fin m) (Fin n) ℝ ↦ Aᵀ :=
  Measurable.of_eval_matrix _ fun _ _ ↦ Matrix.measurable_apply

private theorem measurable_matrix_smul {m n : ℕ} (c : ℝ) :
    Measurable fun A : Matrix (Fin m) (Fin n) ℝ ↦ c • A :=
  Measurable.of_eval_matrix _ fun _ _ ↦ measurable_const.mul Matrix.measurable_apply

private theorem measurable_matrix_neg {m n : ℕ} :
    Measurable fun A : Matrix (Fin m) (Fin n) ℝ ↦ -A :=
  Measurable.of_eval_matrix _ fun _ _ ↦ Matrix.measurable_apply.neg

private theorem measurable_matrix_add_transpose {n : ℕ} :
    Measurable fun A : Matrix (Fin n) (Fin n) ℝ ↦ A + Aᵀ :=
  Measurable.of_eval_matrix _ fun _ _ ↦ Matrix.measurable_apply.add Matrix.measurable_apply

/-- A random $m \times n$ real matrix $Y$ on $(\Omega, \mu)$ is $\mathcal{SPM}$-bi-invariant if
left-multiplication by any $Q_m \in \mathcal{SPM}_m$ and right-multiplication by any $Q_n \in
\mathcal{SPM}_n$ each preserve the law of $Y$. -/
def IsSPMBiInvariant {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Y : Ω → Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ Qm ∈ spmSet m, ∀ Qn ∈ spmSet n,
    IdentDistrib Y (fun ω ↦ Qm * Y ω) μ μ ∧ IdentDistrib Y (fun ω ↦ Y ω * Qn) μ μ

/-- Definitional unfolding of `IsSPMBiInvariant`. -/
theorem isSPMBiInvariant_def {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Y : Ω → Matrix (Fin m) (Fin n) ℝ) :
    IsSPMBiInvariant μ Y ↔
      ∀ Qm ∈ spmSet m, ∀ Qn ∈ spmSet n,
        IdentDistrib Y (fun ω ↦ Qm * Y ω) μ μ ∧ IdentDistrib Y (fun ω ↦ Y ω * Qn) μ μ := Iff.rfl

/-- An $\mathcal{SPM}$-bi-invariant random matrix is almost everywhere measurable. -/
theorem IsSPMBiInvariant.aemeasurable {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : Ω → Matrix (Fin m) (Fin n) ℝ} (hY : IsSPMBiInvariant μ Y) : AEMeasurable Y μ :=
  (hY 1 one_mem_spmSet 1 one_mem_spmSet).1.aemeasurable_fst

/-- Left-multiplication invariance for an $\mathcal{SPM}$-bi-invariant random matrix. -/
theorem IsSPMBiInvariant.identDistrib_mul_left {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Y : Ω → Matrix (Fin m) (Fin n) ℝ} (hY : IsSPMBiInvariant μ Y)
    {Qm : Matrix (Fin m) (Fin m) ℝ} (hQm : Qm ∈ spmSet m) :
    IdentDistrib Y (fun ω ↦ Qm * Y ω) μ μ :=
  (hY Qm hQm 1 one_mem_spmSet).1

/-- Right-multiplication invariance for an $\mathcal{SPM}$-bi-invariant random matrix. -/
theorem IsSPMBiInvariant.identDistrib_mul_right {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Y : Ω → Matrix (Fin m) (Fin n) ℝ} (hY : IsSPMBiInvariant μ Y)
    {Qn : Matrix (Fin n) (Fin n) ℝ} (hQn : Qn ∈ spmSet n) :
    IdentDistrib Y (fun ω ↦ Y ω * Qn) μ μ :=
  (hY 1 one_mem_spmSet Qn hQn).2

/-- Simultaneous left- and right-multiplication invariance $Y \stackrel{d}{=} Q_m Y Q_n$ for an
$\mathcal{SPM}$-bi-invariant random matrix. -/
theorem IsSPMBiInvariant.identDistrib_mul_left_right {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Y : Ω → Matrix (Fin m) (Fin n) ℝ} (hY : IsSPMBiInvariant μ Y)
    {Qm : Matrix (Fin m) (Fin m) ℝ} (hQm : Qm ∈ spmSet m)
    {Qn : Matrix (Fin n) (Fin n) ℝ} (hQn : Qn ∈ spmSet n) :
    IdentDistrib Y (fun ω ↦ Qm * Y ω * Qn) μ μ := by
  refine (hY.identDistrib_mul_left hQm).trans ?_
  simpa [Function.comp_def, Matrix.mul_assoc] using
    (hY.identDistrib_mul_right hQn).comp (measurable_matrix_mul_left Qm)

/-- Scalar multiples of an $\mathcal{SPM}$-bi-invariant random matrix are $\mathcal{SPM}$-bi-
invariant. -/
theorem IsSPMBiInvariant.smul {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : Ω → Matrix (Fin m) (Fin n) ℝ} (hY : IsSPMBiInvariant μ Y) (c : ℝ) :
    IsSPMBiInvariant μ (fun ω ↦ c • Y ω) := fun Qm hQm Qn hQn ↦
  ⟨by simpa [Function.comp_def, Matrix.mul_smul] using
        (hY.identDistrib_mul_left hQm).comp (measurable_matrix_smul c),
   by simpa [Function.comp_def, Matrix.smul_mul] using
        (hY.identDistrib_mul_right hQn).comp (measurable_matrix_smul c)⟩

/-- Negation preserves $\mathcal{SPM}$-bi-invariance. -/
theorem IsSPMBiInvariant.neg {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : Ω → Matrix (Fin m) (Fin n) ℝ} (hY : IsSPMBiInvariant μ Y) :
    IsSPMBiInvariant μ (fun ω ↦ -Y ω) := by
  simpa using hY.smul (-1 : ℝ)

/-- The transpose of an $\mathcal{SPM}$-bi-invariant random matrix is $\mathcal{SPM}$-bi-invariant.
-/
theorem IsSPMBiInvariant.transpose {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : Ω → Matrix (Fin m) (Fin n) ℝ} (hY : IsSPMBiInvariant μ Y) :
    IsSPMBiInvariant μ (fun ω ↦ (Y ω)ᵀ) := fun Qn hQn Qm hQm ↦
  ⟨by simpa [Function.comp_def, Matrix.transpose_mul, Matrix.transpose_transpose] using
        (hY.identDistrib_mul_right (transpose_mem_spmSet hQn)).comp measurable_matrix_transpose,
   by simpa [Function.comp_def, Matrix.transpose_mul, Matrix.transpose_transpose] using
        (hY.identDistrib_mul_left (transpose_mem_spmSet hQm)).comp measurable_matrix_transpose⟩

/-- A random $n \times n$ real matrix $Z$ on $(\Omega, \mu)$ is $\mathcal{SPM}$-conjugation-
invariant if $Z \stackrel{d}{=} Q Z Q^{\mathsf{T}}$ for every $Q \in \mathcal{SPM}_n$. -/
def IsSPMConjInvariant {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Z : Ω → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ Q ∈ spmSet n, IdentDistrib Z (fun ω ↦ Q * Z ω * Qᵀ) μ μ

/-- Definitional unfolding of `IsSPMConjInvariant`. -/
theorem isSPMConjInvariant_def {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Z : Ω → Matrix (Fin n) (Fin n) ℝ) :
    IsSPMConjInvariant μ Z ↔ ∀ Q ∈ spmSet n, IdentDistrib Z (fun ω ↦ Q * Z ω * Qᵀ) μ μ := Iff.rfl

/-- An $\mathcal{SPM}$-conjugation-invariant random matrix is almost everywhere measurable. -/
theorem IsSPMConjInvariant.aemeasurable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : Ω → Matrix (Fin n) (Fin n) ℝ} (hZ : IsSPMConjInvariant μ Z) : AEMeasurable Z μ :=
  (hZ 1 one_mem_spmSet).aemeasurable_fst

/-- Scalar multiples of an $\mathcal{SPM}$-conjugation-invariant random matrix are
$\mathcal{SPM}$-conjugation-invariant. -/
theorem IsSPMConjInvariant.smul {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : Ω → Matrix (Fin n) (Fin n) ℝ} (hZ : IsSPMConjInvariant μ Z) (c : ℝ) :
    IsSPMConjInvariant μ (fun ω ↦ c • Z ω) := fun Q hQ ↦ by
  simpa [Function.comp_def, Matrix.mul_smul, Matrix.smul_mul] using
    (hZ Q hQ).comp (measurable_matrix_smul c)

/-- Negation preserves $\mathcal{SPM}$-conjugation-invariance. -/
theorem IsSPMConjInvariant.neg {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : Ω → Matrix (Fin n) (Fin n) ℝ} (hZ : IsSPMConjInvariant μ Z) :
    IsSPMConjInvariant μ (fun ω ↦ -Z ω) := fun Q hQ ↦ by
  simpa [Function.comp_def] using (hZ Q hQ).comp measurable_matrix_neg

/-- Every square $\mathcal{SPM}$-bi-invariant random matrix is $\mathcal{SPM}$-conjugation-
invariant. -/
theorem IsSPMBiInvariant.isSPMConjInvariant {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : Ω → Matrix (Fin n) (Fin n) ℝ} (hY : IsSPMBiInvariant μ Y) :
    IsSPMConjInvariant μ Y :=
  fun _ hQ ↦ hY.identDistrib_mul_left_right hQ (transpose_mem_spmSet hQ)

/-- If $Y$ is an $n \times n$ $\mathcal{SPM}$-bi-invariant random matrix, then $Y + Y^{\mathsf{T}}$
is $\mathcal{SPM}$-conjugation-invariant. -/
theorem IsSPMBiInvariant.add_transpose_isSPMConjInvariant {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Y : Ω → Matrix (Fin n) (Fin n) ℝ} (hY : IsSPMBiInvariant μ Y) :
    IsSPMConjInvariant μ (fun ω ↦ Y ω + (Y ω)ᵀ) := by
  intro Q hQ
  have h := (hY.identDistrib_mul_left_right hQ (transpose_mem_spmSet hQ)).comp
    measurable_matrix_add_transpose
  refine h.trans (IdentDistrib.of_ae_eq h.aemeasurable_snd (Filter.Eventually.of_forall fun ω ↦ ?_))
  dsimp only [Function.comp_apply]
  simp [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_add, Matrix.add_mul, mul_assoc]

/-! #### Finite-moment closure (`MemLp` for all natural exponents) -/

/-- If `f` and `g` lie in $L^p(\mu)$ for every natural exponent $p \in \mathbb{N}$, then their
pointwise product `fun ω ↦ f ω * g ω` also lies in $L^p(\mu)$ for every $p \in \mathbb{N}$. -/
theorem memLp_nat_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ}
    (hf : ∀ p : ℕ, MemLp f (p : ℝ≥0∞) μ) (hg : ∀ p : ℕ, MemLp g (p : ℝ≥0∞) μ) (p : ℕ) :
    MemLp (fun ω ↦ f ω * g ω) (p : ℝ≥0∞) μ := by
  rcases eq_or_ne p 0 with rfl | hp
  · rw [Nat.cast_zero, memLp_zero_iff_aestronglyMeasurable]
    exact AEStronglyMeasurable.mul (hf 0).aestronglyMeasurable (hg 0).aestronglyMeasurable
  · have htriple : ENNReal.HolderTriple ((2 * p : ℕ) : ℝ≥0∞) ((2 * p : ℕ) : ℝ≥0∞) (p : ℝ≥0∞) := by
      refine ⟨?_⟩
      have h20 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
      have h2_top : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
      rw [Nat.cast_mul, Nat.cast_ofNat, ENNReal.mul_inv (Or.inl h20) (Or.inl h2_top), ← add_mul,
        ← two_mul, ENNReal.mul_inv_cancel h20 h2_top, one_mul]
    exact MemLp.fun_mul (hf (2 * p)) (hg (2 * p)) (hpqr := htriple)

/-- On a finite measure space, any multivariate polynomial evaluated on random variables belonging
to $\bigcap_{p \in \mathbb{N}} L^p(\mu)$ again belongs to $\bigcap_{p \in \mathbb{N}} L^p(\mu)$. -/
theorem memLp_nat_mvPolynomial_eval {σ Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (P : MvPolynomial σ ℝ) {v : σ → Ω → ℝ}
    (hv : ∀ s : σ, ∀ p : ℕ, MemLp (v s) (p : ℝ≥0∞) μ) (p : ℕ) :
    MemLp (fun ω ↦ MvPolynomial.eval (fun s ↦ v s ω) P) (p : ℝ≥0∞) μ := by
  induction P using MvPolynomial.induction_on generalizing p with
  | C a => simpa using memLp_const a
  | add P Q ihP ihQ =>
      simp_rw [map_add]
      exact MemLp.add (ihP p) (ihQ p)
  | mul_X P s ihP =>
      simp_rw [map_mul, MvPolynomial.eval_X]
      exact memLp_nat_mul ihP (hv s) p

/-- On a finite measure space, any multivariate polynomial in random variables belonging to
$\bigcap_{p \in \mathbb{N}} L^p(\mu)$ is Bochner integrable. -/
theorem integrable_mvPolynomial_eval {σ Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (P : MvPolynomial σ ℝ) {v : σ → Ω → ℝ}
    (hv : ∀ s : σ, ∀ p : ℕ, MemLp (v s) (p : ℝ≥0∞) μ) :
    Integrable (fun ω ↦ MvPolynomial.eval (fun s ↦ v s ω) P) μ := by
  rw [← memLp_one_iff_integrable]; simpa using memLp_nat_mvPolynomial_eval P hv 1

/-! #### Standing Random Matrix Ensemble $X_{m,n}$ -/

/-- The standing random matrix ensemble $X_{m,n} \in \mathcal{M}_{m,n}(\mathbb{R})$ of the paper:
its $mn$ entries are mutually independent, identically distributed, symmetric
($X_{ij} \stackrel{d}{=} -X_{ij}$), have unit variance $\mathrm{Var}(X_{ij}) = 1$, and have finite
moments of all orders ($X_{ij} \in L^p(\mu)$ for all $p \in \mathbb{N}$). -/
def IsSymmetricUnitVarMatrix {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → Matrix (Fin m) (Fin n) ℝ) : Prop :=
  iIndepFun (fun (p : Fin m × Fin n) ω ↦ X ω p.1 p.2) μ ∧
    (∀ p q : Fin m × Fin n,
      IdentDistrib (fun ω ↦ X ω p.1 p.2) (fun ω ↦ X ω q.1 q.2) μ μ) ∧
    (∀ (i : Fin m) (j : Fin n),
      IdentDistrib (fun ω ↦ X ω i j) (fun ω ↦ -X ω i j) μ μ) ∧
    (∀ (i : Fin m) (j : Fin n), variance (fun ω ↦ X ω i j) μ = 1) ∧
    (∀ (i : Fin m) (j : Fin n) (p : ℕ), MemLp (fun ω ↦ X ω i j) (p : ℝ≥0∞) μ)

/-- Definitional unfolding of `IsSymmetricUnitVarMatrix`. -/
theorem isSymmetricUnitVarMatrix_def {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → Matrix (Fin m) (Fin n) ℝ) :
    IsSymmetricUnitVarMatrix μ X ↔
      iIndepFun (fun (p : Fin m × Fin n) ω ↦ X ω p.1 p.2) μ ∧
        (∀ p q : Fin m × Fin n,
          IdentDistrib (fun ω ↦ X ω p.1 p.2) (fun ω ↦ X ω q.1 q.2) μ μ) ∧
        (∀ (i : Fin m) (j : Fin n),
          IdentDistrib (fun ω ↦ X ω i j) (fun ω ↦ -X ω i j) μ μ) ∧
        (∀ (i : Fin m) (j : Fin n), variance (fun ω ↦ X ω i j) μ = 1) ∧
        (∀ (i : Fin m) (j : Fin n) (p : ℕ), MemLp (fun ω ↦ X ω i j) (p : ℝ≥0∞) μ) := Iff.rfl

/-- Mutual independence of entries of a `IsSymmetricUnitVarMatrix` ensemble. -/
theorem IsSymmetricUnitVarMatrix.iIndepFun_entries {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → Matrix (Fin m) (Fin n) ℝ} (hX : IsSymmetricUnitVarMatrix μ X) :
    iIndepFun (fun (p : Fin m × Fin n) ω ↦ X ω p.1 p.2) μ := hX.1

/-- Identical distribution across entries of a `IsSymmetricUnitVarMatrix` ensemble. -/
theorem IsSymmetricUnitVarMatrix.identDistrib_entry {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → Matrix (Fin m) (Fin n) ℝ} (hX : IsSymmetricUnitVarMatrix μ X)
    (p q : Fin m × Fin n) :
    IdentDistrib (fun ω ↦ X ω p.1 p.2) (fun ω ↦ X ω q.1 q.2) μ μ := hX.2.1 p q

/-- Sign symmetry $X_{ij} \stackrel{d}{=} -X_{ij}$ of each entry of `IsSymmetricUnitVarMatrix`. -/
theorem IsSymmetricUnitVarMatrix.identDistrib_neg_entry {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → Matrix (Fin m) (Fin n) ℝ} (hX : IsSymmetricUnitVarMatrix μ X)
    (i : Fin m) (j : Fin n) :
    IdentDistrib (fun ω ↦ X ω i j) (fun ω ↦ -X ω i j) μ μ := hX.2.2.1 i j

/-- Unit variance $\mathrm{Var}(X_{ij}) = 1$ of each entry of `IsSymmetricUnitVarMatrix`. -/
theorem IsSymmetricUnitVarMatrix.variance_entry {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → Matrix (Fin m) (Fin n) ℝ} (hX : IsSymmetricUnitVarMatrix μ X)
    (i : Fin m) (j : Fin n) :
    variance (fun ω ↦ X ω i j) μ = 1 := hX.2.2.2.1 i j

/-- Finite $L^p$ moments of all natural orders $p \in \mathbb{N}$ for each entry of
`IsSymmetricUnitVarMatrix`. -/
theorem IsSymmetricUnitVarMatrix.memLp_entry {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → Matrix (Fin m) (Fin n) ℝ} (hX : IsSymmetricUnitVarMatrix μ X)
    (i : Fin m) (j : Fin n) (p : ℕ) :
    MemLp (fun ω ↦ X ω i j) (p : ℝ≥0∞) μ := hX.2.2.2.2 i j p

/-- Finite $L^p$ moments for all finite $p \in [0, \infty)$ on a probability space. -/
theorem IsSymmetricUnitVarMatrix.memLp_entry_ennreal {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hX : IsSymmetricUnitVarMatrix μ X) (i : Fin m) (j : Fin n) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun ω ↦ X ω i j) p μ := by
  let k : ℕ := ⌈p.toReal⌉₊
  refine (hX.memLp_entry i j k).mono_exponent ?_
  calc p = ENNReal.ofReal p.toReal := (ENNReal.ofReal_toReal hp).symm
    _ ≤ ENNReal.ofReal (k : ℝ) := ENNReal.ofReal_le_ofReal (Nat.le_ceil p.toReal)
    _ = (k : ℝ≥0∞) := ENNReal.ofReal_natCast k

/-- Almost everywhere measurability of each entry of `IsSymmetricUnitVarMatrix`. -/
theorem IsSymmetricUnitVarMatrix.aemeasurable_entry {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → Matrix (Fin m) (Fin n) ℝ} (hX : IsSymmetricUnitVarMatrix μ X)
    (i : Fin m) (j : Fin n) :
    AEMeasurable (fun ω ↦ X ω i j) μ := (hX.identDistrib_neg_entry i j).aemeasurable_fst

/-- Almost everywhere measurability of a `IsSymmetricUnitVarMatrix` random matrix. -/
theorem IsSymmetricUnitVarMatrix.aemeasurable {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → Matrix (Fin m) (Fin n) ℝ} (hX : IsSymmetricUnitVarMatrix μ X) :
    AEMeasurable X μ :=
  (Matrix.measurable_of (Fin m) (Fin n) ℝ).comp_aemeasurable
    (.of_eval fun i ↦ .of_eval fun j ↦ hX.aemeasurable_entry i j)

/-- Bochner integrability of each entry of `IsSymmetricUnitVarMatrix`. -/
theorem IsSymmetricUnitVarMatrix.integrable_entry {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → Matrix (Fin m) (Fin n) ℝ} (hX : IsSymmetricUnitVarMatrix μ X)
    (i : Fin m) (j : Fin n) :
    Integrable (fun ω ↦ X ω i j) μ := by
  rw [← memLp_one_iff_integrable]; simpa using hX.memLp_entry i j 1

/-- Every entry of `IsSymmetricUnitVarMatrix` has mean zero: $\mathbb{E}[X_{ij}] = 0$. -/
theorem IsSymmetricUnitVarMatrix.integral_entry_eq_zero {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → Matrix (Fin m) (Fin n) ℝ} (hX : IsSymmetricUnitVarMatrix μ X)
    (i : Fin m) (j : Fin n) :
    ∫ ω, X ω i j ∂μ = 0 := by
  have heq := (hX.identDistrib_neg_entry i j).integral_eq; rw [integral_neg] at heq; linarith

/-- Every entry of `IsSymmetricUnitVarMatrix` has unit second moment:
$\mathbb{E}[X_{ij}^2] = 1$. -/
theorem IsSymmetricUnitVarMatrix.integral_entry_sq_eq_one {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hX : IsSymmetricUnitVarMatrix μ X) (i : Fin m) (j : Fin n) :
    ∫ ω, (X ω i j) ^ 2 ∂μ = 1 := by
  have hvar := variance_of_integral_eq_zero (hX.aemeasurable_entry i j)
    (hX.integral_entry_eq_zero i j)
  rw [hX.variance_entry i j] at hvar; exact hvar.symm

/-- Every `IsSymmetricUnitVarMatrix` random matrix $X_{m,n}$ is $\mathcal{SPM}$-bi-invariant. -/
theorem IsSymmetricUnitVarMatrix.isSPMBiInvariant {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hX : IsSymmetricUnitVarMatrix μ X) :
    IsSPMBiInvariant μ X := by
  have hreconstruct : ∀ g : SignedPerm m, ∀ h : SignedPerm n,
      IdentDistrib X (fun ω ↦ signedPermMatrix g * X ω * (signedPermMatrix h)ᵀ) μ μ := by
    intro g h
    let e : Fin m × Fin n ≃ Fin m × Fin n := g.perm.symm.prodCongr h.perm.symm
    let sgn : Fin m × Fin n → ℝ := fun p ↦
      (if g.sign (g.perm.symm p.1) then (-1 : ℝ) else 1) *
        (if h.sign (h.perm.symm p.2) then (-1 : ℝ) else 1)
    let U : Fin m × Fin n → Ω → ℝ := fun p ω ↦ X ω p.1 p.2
    let V : Fin m × Fin n → Ω → ℝ := fun p ω ↦ sgn p * X ω (e p).1 (e p).2
    have hUV : ∀ p : Fin m × Fin n, IdentDistrib (U p) (V p) μ μ := fun p ↦ by
      have hid1 : IdentDistrib (U p) (U (e p)) μ μ := hX.identDistrib_entry p (e p)
      have hsgn : sgn p = 1 ∨ sgn p = -1 := by
        dsimp only [sgn]; cases g.sign (g.perm.symm p.1) <;> cases h.sign (h.perm.symm p.2) <;> simp
      rcases hsgn with hs1 | hs_neg
      · have hv_eq : V p = U (e p) := by ext ω; simp [V, U, hs1]
        rw [hv_eq]; exact hid1
      · have hv_eq : V p = fun ω ↦ -X ω (e p).1 (e p).2 := by ext ω; simp [V, hs_neg]
        rw [hv_eq]; exact hid1.trans (hX.identDistrib_neg_entry (e p).1 (e p).2)
    have hpre : iIndepFun (fun p : Fin m × Fin n ↦ U (e p)) μ :=
      hX.iIndepFun_entries.precomp e.injective
    have hV_ind : iIndepFun V μ :=
      hpre.comp (fun (p : Fin m × Fin n) (x : ℝ) ↦ sgn p * x)
        (fun _ ↦ measurable_const.mul measurable_id)
    let toMat : (Fin m × Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ :=
      fun f ↦ Matrix.of fun i j ↦ f (i, j)
    have htoMat : Measurable toMat :=
      Measurable.of_eval_matrix _ fun i j ↦ measurable_pi_apply (i, j)
    have hmat := (IdentDistrib.pi hUV hX.iIndepFun_entries hV_ind).comp htoMat
    have hL : (toMat ∘ fun ω p ↦ U p ω) = X := by ext; rfl
    have hR : (toMat ∘ fun ω p ↦ V p ω) =
        fun ω ↦ signedPermMatrix g * X ω * (signedPermMatrix h)ᵀ := by
      ext ω i j
      simp only [Function.comp_apply, toMat, Matrix.of_apply, V, sgn, e, Equiv.prodCongr_apply,
        Prod.map_fst, Prod.map_snd]
      rw [Matrix.mul_apply, Finset.sum_eq_single (h.perm.symm j)]
      · rw [Matrix.mul_apply, Finset.sum_eq_single (g.perm.symm i)]
        · simp only [Matrix.transpose_apply, signedPermMatrix_apply, Equiv.apply_symm_apply,
            ↓reduceIte, mul_one]; ring
        · intro k _ hk
          have hk' : g.perm k ≠ i := fun h0 ↦ hk (by rw [← h0, Equiv.symm_apply_apply])
          simp [signedPermMatrix_apply, hk']
        · intro habs; exact absurd (Finset.mem_univ _) habs
      · intro l _ hl
        have hl' : h.perm l ≠ j := fun h0 ↦ hl (by rw [← h0, Equiv.symm_apply_apply])
        simp [Matrix.transpose_apply, signedPermMatrix_apply, hl']
      · intro habs; exact absurd (Finset.mem_univ _) habs
    rwa [hL, hR] at hmat
  rintro Qm ⟨gm, rfl⟩ Qn ⟨gn, rfl⟩
  exact ⟨by simpa [signedPermMatrix_one] using hreconstruct gm 1,
    by simpa [signedPermMatrix_one, signedPermMatrix_transpose, inv_inv] using hreconstruct 1 gn⁻¹⟩

/-- For any square `IsSymmetricUnitVarMatrix` random matrix $X_{n,n}$,
$X_{n,n} + X_{n,n}^{\mathsf{T}}$ is $\mathcal{SPM}$-conjugation-invariant. -/
theorem IsSymmetricUnitVarMatrix.add_transpose_isSPMConjInvariant {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → Matrix (Fin n) (Fin n) ℝ} (hX : IsSymmetricUnitVarMatrix μ X) :
    IsSPMConjInvariant μ (fun ω ↦ X ω + (X ω)ᵀ) :=
  hX.isSPMBiInvariant.add_transpose_isSPMConjInvariant

/-- Transpose preserves `IsSymmetricUnitVarMatrix`. -/
theorem IsSymmetricUnitVarMatrix.transpose {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → Matrix (Fin m) (Fin n) ℝ} (hX : IsSymmetricUnitVarMatrix μ X) :
    IsSymmetricUnitVarMatrix μ (fun ω ↦ (X ω)ᵀ) :=
  ⟨hX.iIndepFun_entries.precomp (Equiv.prodComm (Fin n) (Fin m)).injective,
    fun p q ↦ hX.identDistrib_entry p.swap q.swap,
    fun i j ↦ hX.identDistrib_neg_entry j i,
    fun i j ↦ hX.variance_entry j i,
    fun i j p ↦ hX.memLp_entry j i p⟩

/-- Any multivariate polynomial in the entries of a `IsSymmetricUnitVarMatrix` ensemble on a
probability space is Bochner integrable. -/
theorem IsSymmetricUnitVarMatrix.integrable_mvPolynomial {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hX : IsSymmetricUnitVarMatrix μ X) (P : MvPolynomial (Fin m × Fin n) ℝ) :
    Integrable (fun ω ↦ MvPolynomial.eval (fun p ↦ X ω p.1 p.2) P) μ :=
  integrable_mvPolynomial_eval P fun p q ↦ hX.memLp_entry p.1 p.2 q

/-- Any multivariate polynomial in the entries of two `IsSymmetricUnitVarMatrix` ensembles on a
common probability space is Bochner integrable. -/
theorem IsSymmetricUnitVarMatrix.integrable_mvPolynomial_pair {m₁ n₁ m₂ n₂ : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → Matrix (Fin m₁) (Fin n₁) ℝ} {Y : Ω → Matrix (Fin m₂) (Fin n₂) ℝ}
    (hX : IsSymmetricUnitVarMatrix μ X) (hY : IsSymmetricUnitVarMatrix μ Y)
    (P : MvPolynomial ((Fin m₁ × Fin n₁) ⊕ (Fin m₂ × Fin n₂)) ℝ) :
    Integrable (fun ω ↦ MvPolynomial.eval
      (Sum.elim (fun p ↦ X ω p.1 p.2) (fun q ↦ Y ω q.1 q.2)) P) μ :=
  integrable_mvPolynomial_eval P fun s p ↦ by
    cases s with
    | inl ij => exact hX.memLp_entry ij.1 ij.2 p
    | inr ij => exact hY.memLp_entry ij.1 ij.2 p

/-! #### Concrete Rademacher Realizations (Non-Vacuity Witnesses) -/

/-- The Rademacher sign map `Bool → ℝ` sending `true ↦ -1` and `false ↦ 1`. -/
def rademacherSign (b : Bool) : ℝ := if b then -1 else 1

/-- Definitional unfolding of `rademacherSign`. -/
@[simp, grind =]
theorem rademacherSign_apply (b : Bool) : rademacherSign b = if b then -1 else 1 := rfl

private theorem measurable_rademacherSign : Measurable rademacherSign := measurable_of_countable _

/-- Fair coin probability measure $\mathrm{Ber}(\mathrm{true}, \mathrm{false}, 1/2)$ on `Bool`. -/
noncomputable def fairCoinMeasure : Measure Bool :=
  bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩

/-- `fairCoinMeasure` is a probability measure on `Bool`. -/
instance instIsProbabilityMeasureFairCoinMeasure : IsProbabilityMeasure fairCoinMeasure := by
  unfold fairCoinMeasure; infer_instance

private theorem identDistrib_rademacherSign_neg :
    IdentDistrib rademacherSign (fun b ↦ -rademacherSign b) fairCoinMeasure fairCoinMeasure := by
  let pHalf : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  have hhalf : unitInterval.symm pHalf = pHalf := by
    ext; simp [pHalf, unitInterval.coe_symm_eq]; norm_num
  have hnot_map : fairCoinMeasure.map Bool.not = fairCoinMeasure := by
    change (bernoulliMeasure true false pHalf).map Bool.not = bernoulliMeasure true false pHalf
    rw [map_bernoulliMeasure, Bool.not_true, Bool.not_false]
    refine eq_bernoulliMeasure (fun s hs h1 h2 ↦ ?_) (fun s hs h1 h2 ↦ ?_)
      (fun s hs h1 h2 ↦ ?_) (fun s hs h1 h2 ↦ ?_)
    · exact bernoulliMeasure_apply_of_mem_of_mem pHalf hs h2 h1
    · rw [bernoulliMeasure_apply_of_notMem_of_mem pHalf hs h2 h1, hhalf]
    · rw [bernoulliMeasure_apply_of_mem_of_notMem pHalf hs h2 h1, hhalf]
    · exact bernoulliMeasure_apply_of_notMem_of_notMem pHalf hs h2 h1
  have hid_not : IdentDistrib id Bool.not fairCoinMeasure fairCoinMeasure :=
    ⟨measurable_id.aemeasurable, (measurable_of_countable _).aemeasurable,
      by simpa using hnot_map.symm⟩
  have hcomp := hid_not.comp measurable_rademacherSign
  have hfunL : rademacherSign ∘ (id : Bool → Bool) = rademacherSign := rfl
  have hfunR : rademacherSign ∘ Bool.not = fun b ↦ -rademacherSign b := by
    ext b; cases b <;> simp [rademacherSign]
  rwa [hfunL, hfunR] at hcomp

private theorem memLp_rademacherSign (p : ℕ) :
    MemLp rademacherSign (p : ℝ≥0∞) fairCoinMeasure :=
  MemLp.of_bound measurable_rademacherSign.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun b ↦ by cases b <;> simp [rademacherSign])

private theorem variance_rademacherSign : variance rademacherSign fairCoinMeasure = 1 := by
  have hint0 : ∫ b, rademacherSign b ∂fairCoinMeasure = 0 := by
    unfold fairCoinMeasure; rw [integral_bernoulliMeasure]; simp [rademacherSign]; norm_num
  rw [variance_of_integral_eq_zero measurable_rademacherSign.aemeasurable hint0]
  have hsq : (fun b ↦ (rademacherSign b) ^ 2) = fun _ ↦ (1 : ℝ) := by
    ext b; cases b <;> simp [rademacherSign]
  rw [hsq, integral_const, probReal_univ, one_smul]

/-- Sample space of $m \times n$ sign bits `Fin m × Fin n → Bool` for the Rademacher matrix
ensemble. -/
abbrev RademacherSpace (m n : ℕ) : Type := Fin m × Fin n → Bool

/-- Product probability measure on `RademacherSpace m n` with independent fair-coin coordinates. -/
noncomputable def rademacherMeasure (m n : ℕ) : Measure (RademacherSpace m n) :=
  Measure.pi fun _ : Fin m × Fin n ↦ fairCoinMeasure

/-- `rademacherMeasure m n` is a probability measure. -/
instance instIsProbabilityMeasureRademacherMeasure (m n : ℕ) :
    IsProbabilityMeasure (rademacherMeasure m n) := by
  unfold rademacherMeasure; infer_instance

/-- Concrete $m \times n$ Rademacher random matrix on `RademacherSpace m n`. -/
def rademacherMatrix {m n : ℕ} (ω : RademacherSpace m n) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ rademacherSign (ω (i, j))

/-- Entrywise evaluation of `rademacherMatrix`. -/
@[simp, grind =]
theorem rademacherMatrix_apply {m n : ℕ} (ω : RademacherSpace m n) (i : Fin m) (j : Fin n) :
    rademacherMatrix ω i j = rademacherSign (ω (i, j)) := rfl

/-- `rademacherMatrix` is measurable. -/
theorem measurable_rademacherMatrix {m n : ℕ} :
    Measurable (rademacherMatrix (m := m) (n := n)) :=
  Measurable.of_eval_matrix _ fun i j ↦ measurable_rademacherSign.comp (measurable_pi_apply (i, j))

/-- The concrete Rademacher random matrix `rademacherMatrix` satisfies `IsSymmetricUnitVarMatrix`
under `rademacherMeasure m n`. -/
theorem isSymmetricUnitVarMatrix_rademacher (m n : ℕ) :
    IsSymmetricUnitVarMatrix (rademacherMeasure m n) (rademacherMatrix (m := m) (n := n)) := by
  have hmp : ∀ p : Fin m × Fin n,
      MeasurePreserving (Function.eval p) (rademacherMeasure m n) fairCoinMeasure :=
    fun p ↦ measurePreserving_eval (fun _ : Fin m × Fin n ↦ fairCoinMeasure) p
  have hid_base : ∀ p : Fin m × Fin n,
      IdentDistrib (fun ω : RademacherSpace m n ↦ rademacherSign (ω p))
        rademacherSign (rademacherMeasure m n) fairCoinMeasure := fun p ↦
    ⟨(measurable_rademacherSign.comp (measurable_pi_apply p)).aemeasurable,
      measurable_rademacherSign.aemeasurable, by
        rw [← Function.comp_def,
          ← Measure.map_map measurable_rademacherSign (measurable_pi_apply p), (hmp p).map_eq]⟩
  refine ⟨iIndepFun_pi (μ := fun _ : Fin m × Fin n ↦ fairCoinMeasure)
      (X := fun _ ↦ rademacherSign) (fun _ ↦ measurable_rademacherSign.aemeasurable),
    fun p q ↦ (hid_base p).trans (hid_base q).symm,
    fun i j ↦ (hid_base (i, j)).trans
      (identDistrib_rademacherSign_neg.trans ((hid_base (i, j)).symm.comp measurable_neg)),
    fun i j ↦ ?_,
    fun i j p ↦ (hid_base (i, j)).symm.memLp_snd (memLp_rademacherSign p)⟩
  simp_rw [rademacherMatrix_apply]
  rw [(hid_base (i, j)).variance_eq, variance_rademacherSign]

private theorem isSymmetricUnitVarMatrix_pullback {m n : ℕ} {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
    {X : Ω' → Matrix (Fin m) (Fin n) ℝ} (hX : IsSymmetricUnitVarMatrix ν X)
    {π : Ω → Ω'} (hπ : MeasurePreserving π μ ν) :
    IsSymmetricUnitVarMatrix μ (fun ω ↦ X (π ω)) := by
  have hid_entry : ∀ i j, IdentDistrib (fun ω' ↦ X ω' i j) (fun ω ↦ X (π ω) i j) ν μ := by
    intro i j
    let f : Ω' → ℝ := fun ω' ↦ X ω' i j
    have hf : AEMeasurable f ν := hX.aemeasurable_entry i j
    refine ⟨hf, hf.comp_quasiMeasurePreserving hπ.quasiMeasurePreserving, ?_⟩
    change ν.map f = μ.map (f ∘ π)
    rw [← AEMeasurable.map_map_of_aemeasurable _ hπ.measurable.aemeasurable, hπ.map_eq]
    rw [hπ.map_eq]; exact hf
  refine ⟨?_, fun p q ↦ (hid_entry p.1 p.2).symm.trans
      ((hX.identDistrib_entry p q).trans (hid_entry q.1 q.2)),
    fun i j ↦ (hid_entry i j).symm.trans
      ((hX.identDistrib_neg_entry i j).trans ((hid_entry i j).comp measurable_neg)),
    fun i j ↦ by rw [(hid_entry i j).symm.variance_eq, hX.variance_entry i j],
    fun i j p ↦ (hid_entry i j).memLp_snd (hX.memLp_entry i j p)⟩
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  have hpre : (⋂ p ∈ S, (fun ω ↦ X (π ω) p.1 p.2) ⁻¹' sets p) =
      π ⁻¹' (⋂ p ∈ S, (fun ω' ↦ X ω' p.1 p.2) ⁻¹' sets p) := by ext; simp
  have hm_inter : NullMeasurableSet (⋂ p ∈ S, (fun ω' ↦ X ω' p.1 p.2) ⁻¹' sets p) ν :=
    NullMeasurableSet.biInter (Finset.countable_toSet S) fun p hp ↦
      (hX.aemeasurable_entry p.1 p.2).nullMeasurable (hsets p hp)
  rw [hpre, hπ.measure_preimage hm_inter,
    hX.iIndepFun_entries.measure_inter_preimage_eq_mul S hsets]
  exact Finset.prod_congr rfl fun p hp ↦
    (hπ.measure_preimage ((hX.aemeasurable_entry p.1 p.2).nullMeasurable (hsets p hp))).symm

/-- Product probability measure on `RademacherSpace n₁ k × RademacherSpace n₂ k` realizing an
independent pair of Rademacher random matrices. -/
noncomputable def rademacherPairMeasure (n₁ n₂ k : ℕ) :
    Measure (RademacherSpace n₁ k × RademacherSpace n₂ k) :=
  (rademacherMeasure n₁ k).prod (rademacherMeasure n₂ k)

/-- `rademacherPairMeasure n₁ n₂ k` is a probability measure. -/
instance instIsProbabilityMeasureRademacherPairMeasure (n₁ n₂ k : ℕ) :
    IsProbabilityMeasure (rademacherPairMeasure n₁ n₂ k) := by
  unfold rademacherPairMeasure; infer_instance

/-- First Rademacher random matrix on `RademacherSpace n₁ k × RademacherSpace n₂ k`. -/
def rademacherPairFst {n₁ n₂ k : ℕ} (ω : RademacherSpace n₁ k × RademacherSpace n₂ k) :
    Matrix (Fin n₁) (Fin k) ℝ := rademacherMatrix ω.1

/-- Second Rademacher random matrix on `RademacherSpace n₁ k × RademacherSpace n₂ k`. -/
def rademacherPairSnd {n₁ n₂ k : ℕ} (ω : RademacherSpace n₁ k × RademacherSpace n₂ k) :
    Matrix (Fin n₂) (Fin k) ℝ := rademacherMatrix ω.2

/-- `rademacherPairFst` satisfies `IsSymmetricUnitVarMatrix` on `rademacherPairMeasure n₁ n₂ k`. -/
theorem isSymmetricUnitVarMatrix_rademacherPairFst (n₁ n₂ k : ℕ) :
    IsSymmetricUnitVarMatrix (rademacherPairMeasure n₁ n₂ k)
      (rademacherPairFst (n₁ := n₁) (n₂ := n₂) (k := k)) :=
  isSymmetricUnitVarMatrix_pullback (isSymmetricUnitVarMatrix_rademacher n₁ k)
    (measurePreserving_fst (μ := rademacherMeasure n₁ k) (ν := rademacherMeasure n₂ k))

/-- `rademacherPairSnd` satisfies `IsSymmetricUnitVarMatrix` on `rademacherPairMeasure n₁ n₂ k`. -/
theorem isSymmetricUnitVarMatrix_rademacherPairSnd (n₁ n₂ k : ℕ) :
    IsSymmetricUnitVarMatrix (rademacherPairMeasure n₁ n₂ k)
      (rademacherPairSnd (n₁ := n₁) (n₂ := n₂) (k := k)) :=
  isSymmetricUnitVarMatrix_pullback (isSymmetricUnitVarMatrix_rademacher n₂ k)
    (measurePreserving_snd (μ := rademacherMeasure n₁ k) (ν := rademacherMeasure n₂ k))

/-- `rademacherPairFst` and `rademacherPairSnd` are independent on
`rademacherPairMeasure n₁ n₂ k`. -/
theorem indepFun_rademacherPair (n₁ n₂ k : ℕ) :
    IndepFun (rademacherPairFst (n₁ := n₁) (n₂ := n₂) (k := k))
      (rademacherPairSnd (n₁ := n₁) (n₂ := n₂) (k := k))
      (rademacherPairMeasure n₁ n₂ k) :=
  indepFun_prod measurable_rademacherMatrix measurable_rademacherMatrix

/-- Countable infinite-product probability measure on
`ℕ → RademacherSpace n₁ k × RademacherSpace n₂ k` realizing an i.i.d. sequence of independent
Rademacher matrix pairs. -/
noncomputable def rademacherSeqMeasure (n₁ n₂ k : ℕ) :
    Measure (ℕ → RademacherSpace n₁ k × RademacherSpace n₂ k) :=
  Measure.infinitePi fun _ : ℕ ↦ rademacherPairMeasure n₁ n₂ k

/-- `rademacherSeqMeasure n₁ n₂ k` is a probability measure. -/
instance instIsProbabilityMeasureRademacherSeqMeasure (n₁ n₂ k : ℕ) :
    IsProbabilityMeasure (rademacherSeqMeasure n₁ n₂ k) := by
  unfold rademacherSeqMeasure; infer_instance

/-- `t`-th first Rademacher matrix in the countable sequence space. -/
def rademacherSeqFst {n₁ n₂ k : ℕ} (t : ℕ)
    (ω : ℕ → RademacherSpace n₁ k × RademacherSpace n₂ k) : Matrix (Fin n₁) (Fin k) ℝ :=
  rademacherPairFst (ω t)

/-- `t`-th second Rademacher matrix in the countable sequence space. -/
def rademacherSeqSnd {n₁ n₂ k : ℕ} (t : ℕ)
    (ω : ℕ → RademacherSpace n₁ k × RademacherSpace n₂ k) : Matrix (Fin n₂) (Fin k) ℝ :=
  rademacherPairSnd (ω t)

/-- Each `rademacherSeqFst t` satisfies `IsSymmetricUnitVarMatrix` on `rademacherSeqMeasure`. -/
theorem isSymmetricUnitVarMatrix_rademacherSeqFst (n₁ n₂ k t : ℕ) :
    IsSymmetricUnitVarMatrix (rademacherSeqMeasure n₁ n₂ k)
      (rademacherSeqFst (n₁ := n₁) (n₂ := n₂) (k := k) t) :=
  isSymmetricUnitVarMatrix_pullback (isSymmetricUnitVarMatrix_rademacherPairFst n₁ n₂ k)
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ rademacherPairMeasure n₁ n₂ k) t)

/-- Each `rademacherSeqSnd t` satisfies `IsSymmetricUnitVarMatrix` on `rademacherSeqMeasure`. -/
theorem isSymmetricUnitVarMatrix_rademacherSeqSnd (n₁ n₂ k t : ℕ) :
    IsSymmetricUnitVarMatrix (rademacherSeqMeasure n₁ n₂ k)
      (rademacherSeqSnd (n₁ := n₁) (n₂ := n₂) (k := k) t) :=
  isSymmetricUnitVarMatrix_pullback (isSymmetricUnitVarMatrix_rademacherPairSnd n₁ n₂ k)
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ rademacherPairMeasure n₁ n₂ k) t)

/-- Mutual independence of the sequence of pairs `(rademacherSeqFst t, rademacherSeqSnd t)` over
`t : ℕ` under `rademacherSeqMeasure n₁ n₂ k`. -/
theorem iIndepFun_rademacherSeqPair (n₁ n₂ k : ℕ) :
    iIndepFun (fun t ω ↦
      (rademacherSeqFst (n₁ := n₁) (n₂ := n₂) (k := k) t ω,
       rademacherSeqSnd (n₁ := n₁) (n₂ := n₂) (k := k) t ω))
      (rademacherSeqMeasure n₁ n₂ k) :=
  iIndepFun_infinitePi (P := fun _ : ℕ ↦ rademacherPairMeasure n₁ n₂ k)
    (X := fun _ p ↦ (rademacherPairFst p, rademacherPairSnd p))
    (fun _ ↦ (measurable_rademacherMatrix.comp measurable_fst).prodMk
      (measurable_rademacherMatrix.comp measurable_snd))

/-- At each index `t : ℕ`, `rademacherSeqFst t` and `rademacherSeqSnd t` are independent. -/
theorem indepFun_rademacherSeqAt (n₁ n₂ k t : ℕ) :
    IndepFun (rademacherSeqFst (n₁ := n₁) (n₂ := n₂) (k := k) t)
      (rademacherSeqSnd (n₁ := n₁) (n₂ := n₂) (k := k) t)
      (rademacherSeqMeasure n₁ n₂ k) := by
  have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ rademacherPairMeasure n₁ n₂ k) t
  let pairMap : RademacherSpace n₁ k × RademacherSpace n₂ k →
      Matrix (Fin n₁) (Fin k) ℝ × Matrix (Fin n₂) (Fin k) ℝ :=
    fun p ↦ (rademacherPairFst p, rademacherPairSnd p)
  have hm : Measurable pairMap :=
    (measurable_rademacherMatrix.comp measurable_fst).prodMk
      (measurable_rademacherMatrix.comp measurable_snd)
  have heval : Measurable
      (Function.eval t : (ℕ → RademacherSpace n₁ k × RademacherSpace n₂ k) →
        RademacherSpace n₁ k × RademacherSpace n₂ k) :=
    measurable_pi_apply t
  refine indepFun_of_identDistrib_pair (indepFun_rademacherPair n₁ n₂ k)
    ⟨hm.aemeasurable, (hm.comp heval).aemeasurable, ?_⟩
  change (rademacherPairMeasure n₁ n₂ k).map pairMap =
    (rademacherSeqMeasure n₁ n₂ k).map (pairMap ∘ Function.eval t)
  unfold rademacherSeqMeasure
  rw [← Measure.map_map hm heval, hmp.map_eq]

end RandomMatrixInvariance

/-! ### 3. Coefficientwise Expected Polynomials (`expectPoly` & `expectMvPoly`) -/

section ExpectedPolynomials

/-- Coefficientwise Bochner expectation of a univariate random polynomial `F : Ω → ℝ[X]`. Returns
the polynomial with `d`-th coefficient `∫ ω, (F ω).coeff d ∂μ` whenever only finitely many expected
coefficients are nonzero, and `0` otherwise. -/
noncomputable def expectPoly {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (F : Ω → ℝ[X]) : ℝ[X] := by
  classical
  exact if hf : (Function.support fun d : ℕ ↦ ∫ ω, (F ω).coeff d ∂μ).Finite then
    id (AddMonoidAlgebra.ofCoeff
      (Finsupp.ofSupportFinite (fun d : ℕ ↦ ∫ ω, (F ω).coeff d ∂μ) hf))
  else 0

/-- Coefficient formula for `expectPoly` whenever the expected coefficients have finite support. -/
theorem coeff_expectPoly_of_finite {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {F : Ω → ℝ[X]} (hf : (Function.support fun d : ℕ ↦ ∫ ω, (F ω).coeff d ∂μ).Finite) (d : ℕ) :
    (expectPoly μ F).coeff d = ∫ ω, (F ω).coeff d ∂μ := by
  classical
  rw [expectPoly, dite_eq_left hf]
  change (Finsupp.ofSupportFinite (fun d : ℕ ↦ ∫ ω, (F ω).coeff d ∂μ) hf) d = _
  rw [Finsupp.ofSupportFinite_coe]

/-- Coefficient formula for `expectPoly` when all coefficients above degree `N` vanish pointwise. -/
theorem coeff_expectPoly_of_forall_coeff_eq_zero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {F : Ω → ℝ[X]} {N : ℕ} (hdeg : ∀ ω d, N < d → (F ω).coeff d = 0) (d : ℕ) :
    (expectPoly μ F).coeff d = ∫ ω, (F ω).coeff d ∂μ := by
  refine coeff_expectPoly_of_finite μ ((Finset.range (N + 1)).finite_toSet.subset fun k hk ↦ ?_) d
  simp only [Function.mem_support, ne_eq] at hk; simp only [Finset.mem_coe, Finset.mem_range]
  by_contra hkN
  exact hk (by
    simp [show (fun ω ↦ (F ω).coeff k) = 0 from funext fun ω ↦ hdeg ω k (by omega)])

/-- Degree bound for `expectPoly` when all coefficients above `N` vanish pointwise. -/
theorem natDegree_expectPoly_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {F : Ω → ℝ[X]} {N : ℕ} (hdeg : ∀ ω d, N < d → (F ω).coeff d = 0) :
    (expectPoly μ F).natDegree ≤ N := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]; intro d hd
  rw [coeff_expectPoly_of_forall_coeff_eq_zero μ hdeg d]
  simp [show (fun ω ↦ (F ω).coeff d) = 0 from funext fun ω ↦ hdeg ω d hd]

/-- Evaluation of `expectPoly` commutes with Bochner integration for degree-bounded integrable
random polynomials: `(expectPoly μ F).eval x = ∫ ω, (F ω).eval x ∂μ`. -/
theorem eval_expectPoly_of_bounded {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {F : Ω → ℝ[X]} {N : ℕ} (hdeg : ∀ ω d, N < d → (F ω).coeff d = 0)
    (hint : ∀ d ≤ N, Integrable (fun ω ↦ (F ω).coeff d) μ) (x : ℝ) :
    (expectPoly μ F).eval x = ∫ ω, (F ω).eval x ∂μ := by
  have heval_F : ∀ ω, (F ω).eval x = ∑ d ∈ Finset.range (N + 1), (F ω).coeff d * x ^ d := fun ω ↦
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le
      (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (hdeg ω))) x
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_expectPoly_le μ hdeg)) x]
  simp_rw [heval_F, coeff_expectPoly_of_forall_coeff_eq_zero μ hdeg]
  rw [integral_finsetSum _ fun d hd ↦
    (hint d (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd))).mul_const (x ^ d)]
  exact Finset.sum_congr rfl fun _ _ ↦ (integral_mul_const _ _).symm

/-- Expectation of a constant univariate polynomial on a probability space. -/
@[simp]
theorem expectPoly_const {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : ℝ[X]) : expectPoly μ (fun _ ↦ p) = p := by
  ext d
  rw [coeff_expectPoly_of_forall_coeff_eq_zero μ
    (N := p.natDegree) (fun _ _ hd ↦ Polynomial.coeff_eq_zero_of_natDegree_lt hd) d]
  simp

/-- Invariance of `expectPoly` under `IdentDistrib` when `g : α → ℝ[X]` has measurable coefficients.
-/
theorem expectPoly_congr_identDistrib {Ω₁ Ω₂ α : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace α] {μ : Measure Ω₁} {ν : Measure Ω₂} {X : Ω₁ → α} {Y : Ω₂ → α}
    (hXY : IdentDistrib X Y μ ν) {g : α → ℝ[X]}
    (hmeas : ∀ d : ℕ, Measurable fun a ↦ (g a).coeff d) :
    expectPoly μ (fun ω ↦ g (X ω)) = expectPoly ν (fun ω ↦ g (Y ω)) := by
  classical
  have hfun : (fun d : ℕ ↦ ∫ ω, (g (X ω)).coeff d ∂μ) =
      fun d : ℕ ↦ ∫ ω, (g (Y ω)).coeff d ∂ν := funext fun d ↦ (hXY.comp (hmeas d)).integral_eq
  simp only [expectPoly, hfun]

/-- Linearity of `expectPoly` under scalar multiplication for degree-bounded random polynomials. -/
theorem expectPoly_smul_of_bounded {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {F : Ω → ℝ[X]} {N : ℕ} (hdeg : ∀ ω d, N < d → (F ω).coeff d = 0) (c : ℝ) :
    expectPoly μ (fun ω ↦ c • F ω) = c • expectPoly μ F := by
  ext d
  have hdeg' : ∀ ω k, N < k → (c • F ω).coeff k = 0 := fun ω k hk ↦ by simp [hdeg ω k hk]
  rw [coeff_expectPoly_of_forall_coeff_eq_zero μ hdeg' d, AddMonoidAlgebra.coeff_smul_apply,
    coeff_expectPoly_of_forall_coeff_eq_zero μ hdeg d, smul_eq_mul]
  simp_rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, integral_const_mul]

/-- Additivity of `expectPoly` for degree-bounded integrable random polynomials. -/
theorem expectPoly_add_of_bounded {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {F G : Ω → ℝ[X]} {N : ℕ}
    (hdegF : ∀ ω d, N < d → (F ω).coeff d = 0)
    (hdegG : ∀ ω d, N < d → (G ω).coeff d = 0)
    (hintF : ∀ d ≤ N, Integrable (fun ω ↦ (F ω).coeff d) μ)
    (hintG : ∀ d ≤ N, Integrable (fun ω ↦ (G ω).coeff d) μ) :
    expectPoly μ (fun ω ↦ F ω + G ω) = expectPoly μ F + expectPoly μ G := by
  ext d
  have hdegFG : ∀ ω k, N < k → (F ω + G ω).coeff k = 0 := fun ω k hk ↦ by
    simp [hdegF ω k hk, hdegG ω k hk]
  rw [coeff_expectPoly_of_forall_coeff_eq_zero μ hdegFG d, Polynomial.coeff_add,
    coeff_expectPoly_of_forall_coeff_eq_zero μ hdegF d,
    coeff_expectPoly_of_forall_coeff_eq_zero μ hdegG d]
  by_cases hd : d ≤ N
  · simp_rw [Polynomial.coeff_add]; exact integral_add (hintF d hd) (hintG d hd)
  · have hd' : N < d := Nat.lt_of_not_ge hd
    have hF0 : ∀ ω, (F ω).coeff d = 0 := fun ω ↦ hdegF ω d hd'
    have hG0 : ∀ ω, (G ω).coeff d = 0 := fun ω ↦ hdegG ω d hd'
    simp [hF0, hG0]

/-- Coefficientwise Bochner expectation of a multivariate random polynomial
`F : Ω → MvPolynomial σ ℝ`. Returns the multivariate polynomial with `m`-th coefficient
`∫ ω, (F ω).coeff m ∂μ` whenever only finitely many expected coefficients are nonzero, and `0`
otherwise. -/
noncomputable def expectMvPoly {σ Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (F : Ω → MvPolynomial σ ℝ) : MvPolynomial σ ℝ := by
  classical
  exact if hf : (Function.support fun m : σ →₀ ℕ ↦ ∫ ω, (F ω).coeff m ∂μ).Finite then
    AddMonoidAlgebra.ofCoeff
      (Finsupp.ofSupportFinite (fun m : σ →₀ ℕ ↦ ∫ ω, (F ω).coeff m ∂μ) hf)
  else 0

/-- Coefficient formula for `expectMvPoly` whenever the expected coefficients have finite support.
-/
theorem coeff_expectMvPoly_of_finite {σ Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {F : Ω → MvPolynomial σ ℝ}
    (hf : (Function.support fun m : σ →₀ ℕ ↦ ∫ ω, (F ω).coeff m ∂μ).Finite) (m : σ →₀ ℕ) :
    (expectMvPoly μ F).coeff m = ∫ ω, (F ω).coeff m ∂μ := by
  classical
  rw [expectMvPoly, dite_eq_left hf]
  change (Finsupp.ofSupportFinite (fun m : σ →₀ ℕ ↦ ∫ ω, (F ω).coeff m ∂μ) hf) m = _
  rw [Finsupp.ofSupportFinite_coe]

/-- Coefficient formula for `expectMvPoly` when all monomials outside a fixed finite set `S` have
zero coefficient pointwise. -/
theorem coeff_expectMvPoly_of_support_subset {σ Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {F : Ω → MvPolynomial σ ℝ} {S : Finset (σ →₀ ℕ)}
    (hS : ∀ ω m, m ∉ S → (F ω).coeff m = 0) (m : σ →₀ ℕ) :
    (expectMvPoly μ F).coeff m = ∫ ω, (F ω).coeff m ∂μ := by
  refine coeff_expectMvPoly_of_finite μ (S.finite_toSet.subset fun k hk ↦ ?_) m
  simp only [Function.mem_support, ne_eq] at hk; simp only [Finset.mem_coe]
  by_contra hkS
  exact hk (by simp [show (fun ω ↦ (F ω).coeff k) = 0 from funext fun ω ↦ hS ω k hkS])

private theorem mvPoly_eq_sum_of_support_subset {σ : Type*} {P : MvPolynomial σ ℝ}
    {S : Finset (σ →₀ ℕ)} (hS : ∀ m, m ∉ S → P.coeff m = 0) :
    P = ∑ m ∈ S, (P.coeff m) • MvPolynomial.monomial m 1 := by
  classical
  ext m
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, smul_eq_mul]
  by_cases hm : m ∈ S
  · rw [Finset.sum_eq_single m]
    · simp
    · intro k _ hkm; rw [ite_eq_right hkm, mul_zero]
    · intro habs; exact absurd hm habs
  · rw [Finset.sum_eq_zero]
    · exact hS m hm
    · intro k hk
      have hkm : k ≠ m := fun h0 ↦ hm (h0 ▸ hk)
      rw [ite_eq_right hkm, mul_zero]

/-- Decomposition of `expectMvPoly μ F` as a finite sum over `S` when `F` is supported in `S`. -/
theorem expectMvPoly_eq_sum_of_support_subset {σ Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {F : Ω → MvPolynomial σ ℝ} {S : Finset (σ →₀ ℕ)}
    (hS : ∀ ω m, m ∉ S → (F ω).coeff m = 0) :
    expectMvPoly μ F =
      ∑ m ∈ S, MvPolynomial.monomial m (∫ ω, (F ω).coeff m ∂μ) := by
  have hexp_S : ∀ m, m ∉ S → (expectMvPoly μ F).coeff m = 0 := fun m hm ↦ by
    rw [coeff_expectMvPoly_of_support_subset μ hS m]
    simp [show (fun ω ↦ (F ω).coeff m) = 0 from funext fun ω ↦ hS ω m hm]
  rw [mvPoly_eq_sum_of_support_subset hexp_S]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [coeff_expectMvPoly_of_support_subset μ hS m, ← LinearMap.map_smul, smul_eq_mul, mul_one]

/-- Evaluation of `expectMvPoly` commutes with Bochner integration for finitely-supported integrable
multivariate random polynomials. -/
theorem eval_expectMvPoly_of_support_subset {σ Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {F : Ω → MvPolynomial σ ℝ} {S : Finset (σ →₀ ℕ)}
    (hS : ∀ ω m, m ∉ S → (F ω).coeff m = 0)
    (hint : ∀ m ∈ S, Integrable (fun ω ↦ (F ω).coeff m) μ) (v : σ → ℝ) :
    MvPolynomial.eval v (expectMvPoly μ F) = ∫ ω, MvPolynomial.eval v (F ω) ∂μ := by
  have hF_eval : ∀ ω, MvPolynomial.eval v (F ω) =
      ∑ m ∈ S, (F ω).coeff m * m.prod fun n e ↦ v n ^ e := by
    intro ω
    have hsum' : F ω = ∑ m ∈ S, MvPolynomial.monomial m ((F ω).coeff m) := by
      nth_rw 1 [mvPoly_eq_sum_of_support_subset (hS ω)]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← LinearMap.map_smul, smul_eq_mul, mul_one]
    nth_rw 1 [hsum']
    rw [map_sum]
    exact Finset.sum_congr rfl fun m _ ↦ MvPolynomial.eval_monomial
  rw [expectMvPoly_eq_sum_of_support_subset μ hS, map_sum]
  simp_rw [MvPolynomial.eval_monomial, hF_eval]
  rw [integral_finsetSum _ fun m hm ↦ (hint m hm).mul_const _]
  exact Finset.sum_congr rfl fun _ _ ↦ (integral_mul_const _ _).symm

/-- Expectation of a constant multivariate polynomial on a probability space. -/
@[simp]
theorem expectMvPoly_const {σ Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (P : MvPolynomial σ ℝ) :
    expectMvPoly μ (fun _ ↦ P) = P := by
  classical
  ext m
  rw [coeff_expectMvPoly_of_support_subset μ (S := P.support)
    (fun _ k hk ↦ MvPolynomial.notMem_support_iff.mp hk) m]
  simp

/-- Invariance of `expectMvPoly` under `IdentDistrib` when `g : α → MvPolynomial σ ℝ` has measurable
coefficients. -/
theorem expectMvPoly_congr_identDistrib {σ Ω₁ Ω₂ α : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] [MeasurableSpace α] {μ : Measure Ω₁} {ν : Measure Ω₂}
    {X : Ω₁ → α} {Y : Ω₂ → α} (hXY : IdentDistrib X Y μ ν) {g : α → MvPolynomial σ ℝ}
    (hmeas : ∀ m : σ →₀ ℕ, Measurable fun a ↦ (g a).coeff m) :
    expectMvPoly μ (fun ω ↦ g (X ω)) = expectMvPoly ν (fun ω ↦ g (Y ω)) := by
  classical
  have hfun : (fun m : σ →₀ ℕ ↦ ∫ ω, (g (X ω)).coeff m ∂μ) =
      fun m : σ →₀ ℕ ↦ ∫ ω, (g (Y ω)).coeff m ∂ν :=
    funext fun m ↦ (hXY.comp (hmeas m)).integral_eq
  simp only [expectMvPoly, hfun]

/-- Commutation of `expectMvPoly` with any $\mathbb{R}$-linear map
`L : MvPolynomial σ ℝ →ₗ[ℝ] MvPolynomial τ ℝ` on finitely-supported integrable random polynomials.
-/
theorem map_linearMap_expectMvPoly_of_support_subset {σ τ Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (L : MvPolynomial σ ℝ →ₗ[ℝ] MvPolynomial τ ℝ)
    {F : Ω → MvPolynomial σ ℝ} {S : Finset (σ →₀ ℕ)}
    (hS : ∀ ω m, m ∉ S → (F ω).coeff m = 0)
    (hint : ∀ m ∈ S, Integrable (fun ω ↦ (F ω).coeff m) μ) :
    L (expectMvPoly μ F) = expectMvPoly μ (fun ω ↦ L (F ω)) := by
  classical
  let T : Finset (τ →₀ ℕ) := S.biUnion fun m ↦ (L (MvPolynomial.monomial m 1)).support
  have hLF_supp : ∀ ω n, n ∉ T → (L (F ω)).coeff n = 0 := fun ω n hn ↦ by
    rw [mvPoly_eq_sum_of_support_subset (hS ω), map_sum, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [LinearMap.map_smul, MvPolynomial.coeff_smul, smul_eq_mul,
      MvPolynomial.notMem_support_iff.mp (fun hmem ↦ hn (Finset.mem_biUnion.mpr ⟨m, hm, hmem⟩)),
      mul_zero]
  have hexp_S : ∀ m, m ∉ S → (expectMvPoly μ F).coeff m = 0 := fun m hm ↦ by
    rw [coeff_expectMvPoly_of_support_subset μ hS m]
    simp [show (fun ω ↦ (F ω).coeff m) = 0 from funext fun ω ↦ hS ω m hm]
  ext n
  rw [coeff_expectMvPoly_of_support_subset μ hLF_supp n]
  conv_lhs => rw [mvPoly_eq_sum_of_support_subset hexp_S, map_sum, MvPolynomial.coeff_sum]
  simp_rw [LinearMap.map_smul, MvPolynomial.coeff_smul, smul_eq_mul,
    coeff_expectMvPoly_of_support_subset μ hS]
  conv_rhs => enter [2, ω]; rw [mvPoly_eq_sum_of_support_subset (hS ω), map_sum,
    MvPolynomial.coeff_sum]
  simp_rw [LinearMap.map_smul, MvPolynomial.coeff_smul, smul_eq_mul]
  rw [integral_finsetSum _ fun m hm ↦ (hint m hm).mul_const _]
  exact Finset.sum_congr rfl fun _ _ ↦ (integral_mul_const _ _).symm

/-- Commutation of a linear map `L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ[X]` with expectations on
finitely-supported integrable multivariate random polynomials. -/
theorem map_linearMap_to_poly_expectMvPoly_of_support_subset {σ Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ[X])
    {F : Ω → MvPolynomial σ ℝ} {S : Finset (σ →₀ ℕ)}
    (hS : ∀ ω m, m ∉ S → (F ω).coeff m = 0)
    (hint : ∀ m ∈ S, Integrable (fun ω ↦ (F ω).coeff m) μ) :
    L (expectMvPoly μ F) = expectPoly μ (fun ω ↦ L (F ω)) := by
  let N : ℕ := S.sup fun m ↦ (L (MvPolynomial.monomial m 1)).natDegree
  have hLF_deg : ∀ ω d, N < d → (L (F ω)).coeff d = 0 := fun ω d hd ↦ by
    rw [mvPoly_eq_sum_of_support_subset (hS ω), map_sum, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [LinearMap.map_smul, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
      Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (Finset.le_sup (f := fun k ↦ (L (MvPolynomial.monomial k 1)).natDegree) hm)
          hd),
      mul_zero]
  have hexp_S : ∀ m, m ∉ S → (expectMvPoly μ F).coeff m = 0 := fun m hm ↦ by
    rw [coeff_expectMvPoly_of_support_subset μ hS m]
    simp [show (fun ω ↦ (F ω).coeff m) = 0 from funext fun ω ↦ hS ω m hm]
  ext d
  rw [coeff_expectPoly_of_forall_coeff_eq_zero μ hLF_deg d]
  conv_lhs => rw [mvPoly_eq_sum_of_support_subset hexp_S, map_sum, Polynomial.finsetSum_coeff]
  simp_rw [LinearMap.map_smul, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
    coeff_expectMvPoly_of_support_subset μ hS]
  conv_rhs => enter [2, ω]; rw [mvPoly_eq_sum_of_support_subset (hS ω), map_sum,
    Polynomial.finsetSum_coeff]
  simp_rw [LinearMap.map_smul, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  rw [integral_finsetSum _ fun m hm ↦ (hint m hm).mul_const _]
  exact Finset.sum_congr rfl fun _ _ ↦ (integral_mul_const _ _).symm

end ExpectedPolynomials

/-! ### 4. Classical RMT Drift Vector Fields & Nodal Second-Derivative Trick -/

section ClassicalDriftsAndNodalTrick

/-- Drift vector field of the classical $\beta$-Hermite (Dyson Brownian motion) eigenvalue SDE:
$\frac{\beta}{2} \sum_{j \neq i} \frac{1}{\lambda_i - \lambda_j}$. -/
noncomputable def hermiteDrift {n : ℕ} (β : ℝ) (lam : Fin n → ℝ) (i : Fin n) : ℝ :=
  (β / 2) * ∑ j ∈ Finset.univ.erase i, 1 / (lam i - lam j)

/-- Definitional unfolding of `hermiteDrift`. -/
@[simp, grind =]
theorem hermiteDrift_apply {n : ℕ} (β : ℝ) (lam : Fin n → ℝ) (i : Fin n) :
    hermiteDrift β lam i = (β / 2) * ∑ j ∈ Finset.univ.erase i, 1 / (lam i - lam j) := rfl

/-- Drift vector field of the classical $\beta$-Laguerre (Wishart) squared-singular-value SDE:
$\beta \left(n + \sum_{j \neq i} \frac{\lambda_i + \lambda_j}{\lambda_i - \lambda_j}\right)$. -/
noncomputable def laguerreDrift {m : ℕ} (β : ℝ) (n : ℕ) (lam : Fin m → ℝ) (i : Fin m) : ℝ :=
  β * ((n : ℝ) + ∑ j ∈ Finset.univ.erase i, (lam i + lam j) / (lam i - lam j))

/-- Definitional unfolding of `laguerreDrift`. -/
@[simp, grind =]
theorem laguerreDrift_apply {m : ℕ} (β : ℝ) (n : ℕ) (lam : Fin m → ℝ) (i : Fin m) :
    laguerreDrift β n lam i =
      β * ((n : ℝ) + ∑ j ∈ Finset.univ.erase i, (lam i + lam j) / (lam i - lam j)) := rfl

/-- Drift vector field of the classical $\beta$-Jacobi eigenvalue SDE:
$\beta \left(p(1 - \lambda_i) - q \lambda_i + \sum_{j \neq i}
\frac{\lambda_i(1 - \lambda_j) + \lambda_j(1 - \lambda_i)}{\lambda_i - \lambda_j}\right)$. -/
noncomputable def jacobiDrift {k : ℕ} (β p q : ℝ) (lam : Fin k → ℝ) (i : Fin k) : ℝ :=
  β * (p * (1 - lam i) - q * lam i +
    ∑ j ∈ Finset.univ.erase i,
      (lam i * (1 - lam j) + lam j * (1 - lam i)) / (lam i - lam j))

/-- Definitional unfolding of `jacobiDrift`. -/
@[simp, grind =]
theorem jacobiDrift_apply {k : ℕ} (β p q : ℝ) (lam : Fin k → ℝ) (i : Fin k) :
    jacobiDrift β p q lam i =
      β * (p * (1 - lam i) - q * lam i +
        ∑ j ∈ Finset.univ.erase i,
          (lam i * (1 - lam j) + lam j * (1 - lam i)) / (lam i - lam j)) := rfl

/-- Nodal monic polynomial $p(x) = \prod_{i=0}^{n-1} (x - \lambda_i)$ associated with a tuple
`lam : Fin n → ℝ`. -/
noncomputable def nodalPoly {n : ℕ} (lam : Fin n → ℝ) : ℝ[X] :=
  ∏ i : Fin n, (Polynomial.X - Polynomial.C (lam i))

/-- Definitional unfolding of `nodalPoly`. -/
theorem nodalPoly_def {n : ℕ} (lam : Fin n → ℝ) :
    nodalPoly lam = ∏ i : Fin n, (Polynomial.X - Polynomial.C (lam i)) := rfl

/-- Pointwise evaluation of `nodalPoly lam` at `x : ℝ`. -/
@[simp, grind =]
theorem eval_nodalPoly {n : ℕ} (lam : Fin n → ℝ) (x : ℝ) :
    (nodalPoly lam).eval x = ∏ i : Fin n, (x - lam i) := by
  simp [nodalPoly_def, Polynomial.eval_prod]

/-- First derivative of `nodalPoly lam` evaluated at node `lam i` equals
$\prod_{j \neq i} (\lambda_i - \lambda_j)$. -/
theorem eval_derivative_nodalPoly {n : ℕ} (lam : Fin n → ℝ) (i : Fin n) :
    (Polynomial.derivative (nodalPoly lam)).eval (lam i) =
      ∏ j ∈ Finset.univ.erase i, (lam i - lam j) := by
  rw [nodalPoly_def, Polynomial.derivative_prod_finset]
  simp_rw [Polynomial.derivative_X_sub_C, mul_one, Polynomial.eval_finsetSum,
    Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  rw [Finset.sum_eq_single i]
  · intro k _ hki
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hki.symm, Finset.mem_univ i⟩) (sub_self _)
  · intro habs; exact absurd (Finset.mem_univ i) habs

/-- When the nodes `lam` are pairwise distinct,
`(Polynomial.derivative (nodalPoly lam)).eval (lam i)` is nonzero for every `i : Fin n`. -/
theorem eval_derivative_nodalPoly_ne_zero {n : ℕ} {lam : Fin n → ℝ}
    (h : Pairwise fun i j ↦ lam i ≠ lam j) (i : Fin n) :
    (Polynomial.derivative (nodalPoly lam)).eval (lam i) ≠ 0 := by
  rw [eval_derivative_nodalPoly]
  exact Finset.prod_ne_zero_iff.mpr fun j hj ↦ sub_ne_zero.mpr (h (Finset.mem_erase.mp hj).1.symm)

/-- Second derivative of `nodalPoly lam` evaluated at node `lam i` equals
$2 \sum_{j \neq i} \prod_{k \notin \{i, j\}} (\lambda_i - \lambda_k)$. -/
theorem eval_second_derivative_nodalPoly {n : ℕ} (lam : Fin n → ℝ) (i : Fin n) :
    ((Polynomial.derivative^[2] (nodalPoly lam)).eval (lam i)) =
      ∑ j ∈ Finset.univ.erase i,
        2 * ∏ k ∈ (Finset.univ.erase i).erase j, (lam i - lam k) := by
  have hfactor : nodalPoly lam =
      (Polynomial.X - Polynomial.C (lam i)) *
        ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (lam j)) := by
    rw [nodalPoly_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  let q : ℝ[X] := ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (lam j))
  change (Polynomial.derivative (Polynomial.derivative (nodalPoly lam))).eval (lam i) = _
  rw [hfactor]
  change (Polynomial.derivative (Polynomial.derivative
    ((Polynomial.X - Polynomial.C (lam i)) * q))).eval (lam i) = _
  have hd1 : Polynomial.derivative ((Polynomial.X - Polynomial.C (lam i)) * q) =
      q + (Polynomial.X - Polynomial.C (lam i)) * Polynomial.derivative q := by
    rw [Polynomial.derivative_mul, Polynomial.derivative_X_sub_C, one_mul]
  have hd2 : Polynomial.derivative (q + (Polynomial.X - Polynomial.C (lam i)) *
      Polynomial.derivative q) =
      Polynomial.C 2 * Polynomial.derivative q +
        (Polynomial.X - Polynomial.C (lam i)) *
          Polynomial.derivative (Polynomial.derivative q) := by
    rw [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_X_sub_C,
      one_mul, ← add_assoc]
    congr 1; ext d; simp [two_mul]
  rw [hd1, hd2, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero]
  have hderiv_q : Polynomial.derivative q =
      ∑ j ∈ Finset.univ.erase i,
        ∏ k ∈ (Finset.univ.erase i).erase j, (Polynomial.X - Polynomial.C (lam k)) := by
    dsimp only [q]; rw [Polynomial.derivative_prod_finset]
    simp_rw [Polynomial.derivative_X_sub_C, mul_one]
  rw [hderiv_q, Polynomial.eval_finsetSum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [Polynomial.eval_prod]

/-- Nodal logarithmic second-derivative identity: for pairwise distinct nodes
$\lambda_0, \dots, \lambda_{n-1}$, the nodal polynomial $p(x) = \prod_k (x - \lambda_k)$ satisfies
$\frac{p''(\lambda_i)}{p'(\lambda_i)} = \sum_{j \neq i} \frac{2}{\lambda_i - \lambda_j}$. -/
theorem eval_second_derivative_div_derivative_nodalPoly {n : ℕ} {lam : Fin n → ℝ}
    (h : Pairwise fun i j ↦ lam i ≠ lam j) (i : Fin n) :
    ((Polynomial.derivative^[2] (nodalPoly lam)).eval (lam i)) /
        ((Polynomial.derivative (nodalPoly lam)).eval (lam i)) =
      ∑ j ∈ Finset.univ.erase i, 2 / (lam i - lam j) := by
  have hp' : (Polynomial.derivative (nodalPoly lam)).eval (lam i) ≠ 0 :=
    eval_derivative_nodalPoly_ne_zero h i
  rw [eval_derivative_nodalPoly] at hp'
  rw [eval_second_derivative_nodalPoly, eval_derivative_nodalPoly, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hdiff : lam i - lam j ≠ 0 := sub_ne_zero.mpr (h (Finset.mem_erase.mp hj).1.symm)
  have hsplit : ∏ k ∈ Finset.univ.erase i, (lam i - lam k) =
      (lam i - lam j) * ∏ k ∈ (Finset.univ.erase i).erase j, (lam i - lam k) :=
    (Finset.mul_prod_erase (Finset.univ.erase i) (fun k ↦ lam i - lam k) hj).symm
  have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, (lam i - lam k) ≠ 0 := fun h0 ↦
    hp' (by rw [hsplit, h0, mul_zero])
  rw [hsplit]; field_simp [hdiff, hrest]

/-- Relation between the nodal logarithmic second derivative and the classical $\beta = 4$ Hermite
drift: $\frac{p''(\lambda_i)}{p'(\lambda_i)} = \mathrm{hermiteDrift}(4, \lambda, i)$. -/
theorem eval_second_derivative_div_derivative_nodalPoly_eq_hermiteDrift {n : ℕ} {lam : Fin n → ℝ}
    (h : Pairwise fun i j ↦ lam i ≠ lam j) (i : Fin n) :
    ((Polynomial.derivative^[2] (nodalPoly lam)).eval (lam i)) /
        ((Polynomial.derivative (nodalPoly lam)).eval (lam i)) =
      hermiteDrift 4 lam i := by
  rw [eval_second_derivative_div_derivative_nodalPoly h i, hermiteDrift_apply]
  norm_num [Finset.mul_sum, div_eq_mul_inv]

end ClassicalDriftsAndNodalTrick

end Papers.arxiv_2205_00495
