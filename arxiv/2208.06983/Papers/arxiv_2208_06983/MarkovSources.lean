module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferenc Cole Thierrin, Fady Alajaji, Tamás
   Linder, "R\'{e}nyi Cross-Entropy Measures for Common Distributions and Processes with
   Memory", arXiv:2208.06983 (v2), https://arxiv.org/abs/2208.06983v2, DOI:
   https://doi.org/10.3390/e24101417. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_06983.Defs
public import PaperLib.LinearAlgebra.Matrix.PerronGrowth
public import PaperLib.Probability.MarkovChain.Unichain
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.LinearAlgebra.Matrix.Hadamard

/-!
# Rényi and Natural Rényi Cross-Entropy Rates for Finite-State Markov Sources

Formalization of Section 5 (Table 4) of Thierrin, Alajaji, and
Linder (`arXiv:2208.06983v2`): Shannon, Rényi, and Natural Rényi cross-entropy rates between
finite-state time-invariant Markov sources `(p, P)` and `(q, Q)`.

## Main declarations

- `hadamardMul`, `entryRpow`, `entryLog`: entrywise Hadamard product, real power, and real
  logarithm on matrices.
- `markovBlockPMF`, `markovBlockPMF_isProbDist`, `markovBlockPMF_eq_prefixLaw_real`:
  finite-block Markov joint distribution on `Fin (n + 1) → S` and its bridge to
  `TauCeti.Probability.markovChainLaw`.
- `discreteShannonCrossEntropy_markovBlockPMF`, `sum_markovBlockPMF_mul_rpow`,
  `sum_markovBlockPMF_rpow_mul_rpow`, `sum_markovBlockPMF_rpow`: finite-block matrix
  representations.
- `markov_shannonCrossEntropyRate_of_isUnichain`,
  `markov_shannonCrossEntropyRate_of_isStationary`,
  `markov_renyiCrossEntropyRate`, `markov_renyiCrossEntropyRate_eq_max`,
  `markov_naturalRenyiCrossEntropyRate`, `markov_naturalRenyiCrossEntropyRate_eq_max`:
  Section 5 Table 4 asymptotic cross-entropy rates.
- `markovChainLaw_shannonCrossEntropyRate_of_isUnichain`,
  `markovChainLaw_renyiCrossEntropyRate`, `markovChainLaw_naturalRenyiCrossEntropyRate`:
  Section 5 Table 4 asymptotic cross-entropy rates stated directly on
  `TauCeti.Probability.markovChainLaw` prefix laws.

## Source correspondence

- `conference_101719.tex`, Section 5, Table 4.

## Formalization Notes

- None in Section 5 / Table 4.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators Matrix Topology

noncomputable section

namespace Papers.arxiv_2208_06983

section EntrywiseOps

/-- Entrywise Hadamard product `A ⊙ B` of two matrices of the same dimensions. -/
@[expose] def hadamardMul {ι κ R : Type*} [Mul R] (A B : Matrix ι κ R) : Matrix ι κ R :=
  Matrix.hadamard A B

theorem hadamardMul_def {ι κ R : Type*} [Mul R] (A B : Matrix ι κ R) :
    hadamardMul A B = Matrix.of fun i j ↦ A i j * B i j := rfl

theorem hadamardMul_eq_hadamard {ι κ R : Type*} [Mul R] (A B : Matrix ι κ R) :
    hadamardMul A B = Matrix.hadamard A B := rfl

@[simp]
theorem hadamardMul_apply {ι κ R : Type*} [Mul R] (A B : Matrix ι κ R) (i : ι) (j : κ) :
    hadamardMul A B i j = A i j * B i j := rfl

/-- Entrywise real power `A ^ r` of a real matrix. -/
@[expose] def entryRpow {ι κ : Type*} (A : Matrix ι κ ℝ) (r : ℝ) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ (A i j) ^ r

theorem entryRpow_def {ι κ : Type*} (A : Matrix ι κ ℝ) (r : ℝ) :
    entryRpow A r = Matrix.of fun i j ↦ (A i j) ^ r := rfl

@[simp]
theorem entryRpow_apply {ι κ : Type*} (A : Matrix ι κ ℝ) (r : ℝ) (i : ι) (j : κ) :
    entryRpow A r i j = (A i j) ^ r := rfl

/-- Entrywise natural logarithm of a real matrix. -/
@[expose] def entryLog {ι κ : Type*} (A : Matrix ι κ ℝ) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ Real.log (A i j)

theorem entryLog_def {ι κ : Type*} (A : Matrix ι κ ℝ) :
    entryLog A = Matrix.of fun i j ↦ Real.log (A i j) := rfl

@[simp]
theorem entryLog_apply {ι κ : Type*} (A : Matrix ι κ ℝ) (i : ι) (j : κ) :
    entryLog A i j = Real.log (A i j) := rfl

end EntrywiseOps

section BlockPMF

/-- Finite-block joint probability mass function of a time-invariant Markov source `(p, P)` on
paths `w : Fin (n + 1) → S`: `p (w 0) * ∏ t : Fin n, P (w t.castSucc) (w t.succ)`. -/
@[expose] def markovBlockPMF {S : Type*} (p : S → ℝ) (P : Matrix S S ℝ) (n : ℕ)
    (w : Fin (n + 1) → S) : ℝ :=
  p (w 0) * ∏ t : Fin n, P (w t.castSucc) (w t.succ)

theorem markovBlockPMF_def {S : Type*} (p : S → ℝ) (P : Matrix S S ℝ) (n : ℕ) :
    markovBlockPMF p P n = fun w ↦ p (w 0) * ∏ t : Fin n, P (w t.castSucc) (w t.succ) := rfl

@[simp]
theorem markovBlockPMF_apply {S : Type*} (p : S → ℝ) (P : Matrix S S ℝ) (n : ℕ)
    (w : Fin (n + 1) → S) :
    markovBlockPMF p P n w = p (w 0) * ∏ t : Fin n, P (w t.castSucc) (w t.succ) := rfl

private def finOnePiEquiv (S : Type*) : S ≃ (Fin 1 → S) where
  toFun x _ := x
  invFun w := w 0
  left_inv _ := rfl
  right_inv w := funext fun i ↦ by rw [Fin.eq_zero i]

private def finSuccPiEquiv (S : Type*) (n : ℕ) :
    S × (Fin (n + 1) → S) ≃ (Fin (n + 2) → S) where
  toFun p := (Fin.cons p.1 p.2 : Fin (n + 2) → S)
  invFun w := (w 0, Fin.tail w)
  left_inv p := by
    ext
    · simp
    · simp
  right_inv w := by
    ext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp
    · simp; rfl

private lemma prod_fin_cons {S R : Type*} [CommMonoid R] {n : ℕ} (f : S → S → R)
    (x : S) (w : Fin (n + 1) → S) :
    ∏ t : Fin (n + 1),
        f ((Fin.cons x w : Fin (n + 2) → S) t.castSucc)
          ((Fin.cons x w : Fin (n + 2) → S) t.succ) =
      f x (w 0) * ∏ t : Fin n, f (w t.castSucc) (w t.succ) := by
  rw [Fin.prod_univ_succ]
  rfl

private lemma sum_fin_cons {S : Type*} [Fintype S] {n : ℕ}
    (F : (Fin (n + 2) → S) → ℝ) :
    ∑ w : Fin (n + 2) → S, F w =
      ∑ x : S, ∑ w' : Fin (n + 1) → S, F (Fin.cons x w' : Fin (n + 2) → S) := by
  rw [← Fintype.sum_equiv (finSuccPiEquiv S n) _ F fun _ ↦ rfl]
  exact Fintype.sum_prod_type _

private lemma sum_markovWeight_eq_dotProduct_pow_mulVec_one {S : Type*} [Fintype S] [DecidableEq S]
    (u : S → ℝ) (R : Matrix S S ℝ) (n : ℕ) :
    ∑ w : Fin (n + 1) → S, u (w 0) * ∏ t : Fin n, R (w t.castSucc) (w t.succ) =
      u ⬝ᵥ (R ^ n *ᵥ 1) := by
  induction n generalizing u with
  | zero =>
    rw [← Fintype.sum_equiv (finOnePiEquiv S) u
      (fun w ↦ u (w 0) * ∏ t : Fin 0, R (w t.castSucc) (w t.succ)) fun x ↦ by
        simp [finOnePiEquiv]]
    simp [dotProduct, Matrix.one_mulVec]
  | succ n ih =>
    rw [sum_fin_cons]
    have hstep (x : S) :
        ∑ w' : Fin (n + 1) → S,
            u ((Fin.cons x w' : Fin (n + 2) → S) 0) *
              ∏ t : Fin (n + 1),
                R ((Fin.cons x w' : Fin (n + 2) → S) t.castSucc)
                  ((Fin.cons x w' : Fin (n + 2) → S) t.succ) =
          u x * ((R x) ⬝ᵥ (R ^ n *ᵥ 1)) := by
      have hterm (w' : Fin (n + 1) → S) :
          u ((Fin.cons x w' : Fin (n + 2) → S) 0) *
              ∏ t : Fin (n + 1),
                R ((Fin.cons x w' : Fin (n + 2) → S) t.castSucc)
                  ((Fin.cons x w' : Fin (n + 2) → S) t.succ) =
            u x * (R x (w' 0) * ∏ t : Fin n, R (w' t.castSucc) (w' t.succ)) := by
        rw [Fin.cons_zero, prod_fin_cons R x w']
      simp_rw [hterm, ← Finset.mul_sum, ih (R x)]
    simp_rw [hstep]
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    simp only [dotProduct, Matrix.mulVec]

private lemma stochastic_pow_mulVec_one {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (n : ℕ) :
    P ^ n *ᵥ 1 = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih]
    ext i
    simp [Matrix.mulVec, dotProduct, hP.row_sum i]

/-- For a probability distribution `p` and a row-stochastic matrix `P`, `markovBlockPMF p P n`
is a probability distribution on `Fin (n + 1) → S`. -/
theorem markovBlockPMF_isProbDist {S : Type*} [Fintype S]
    {p : S → ℝ} (hp : IsProbDist p) {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (n : ℕ) :
    IsProbDist (markovBlockPMF p P n) := by
  classical
  rw [isProbDist_iff]
  refine ⟨fun w ↦ ?_, ?_⟩
  · exact mul_nonneg (hp.nonneg _) (Finset.prod_nonneg fun t _ ↦ hP.nonneg _ _)
  · simp_rw [markovBlockPMF_apply]
    rw [sum_markovWeight_eq_dotProduct_pow_mulVec_one p P n, stochastic_pow_mulVec_one hP n]
    simpa [dotProduct] using hp.sum_eq_one

/-- **Prefix-law bridge**: `markovBlockPMF p P n w` equals the `.toReal` singleton probability mass
of `{w}` under the `(n + 1)`-step prefix law of `TauCeti.Probability.markovChainLaw`. -/
theorem markovBlockPMF_eq_prefixLaw_real {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    {p : S → ℝ} (hp : IsProbDist p) {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    (n : ℕ) (w : Fin (n + 1) → S) :
    markovBlockPMF p P n w =
      (TauCeti.Probability.prefixLaw
        (TauCeti.Probability.markovChainLaw hp.toPMF.toMeasure
          (Matrix.rowStochastic.toKernel hP.toRowStochastic))
        (fun i x ↦ x i) (n + 1) {w}).toReal := by
  rw [MeasureTheory.Measure.markovChainLaw_prefixLaw_singleton,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton (w 0)), hp.toPMF_apply]
  simp only [Matrix.rowStochastic.toKernel_apply_singleton]
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hp.nonneg (w 0)), ENNReal.toReal_prod]
  simp only [ENNReal.coe_toReal, IsStochasticMatrix.coe_toRowStochastic_apply hP,
    markovBlockPMF_apply]

end BlockPMF

section FiniteBlockIdentities

private lemma log_markovBlockPMF {S : Type*} {q : S → ℝ} {Q : Matrix S S ℝ}
    (hq : ∀ i, 0 < q i) (hQ : ∀ i j, 0 < Q i j) (n : ℕ) (w : Fin (n + 1) → S) :
    Real.log (markovBlockPMF q Q n w) =
      Real.log (q (w 0)) + ∑ t : Fin n, Real.log (Q (w t.castSucc) (w t.succ)) := by
  rw [markovBlockPMF_apply, Real.log_mul (hq _).ne'
    (Finset.prod_pos fun t _ ↦ hQ _ _).ne',
    Real.log_prod fun t _ ↦ (hQ _ _).ne']

private lemma rpow_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ) (r : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma markovBlockPMF_rpow {S : Type*} {p : S → ℝ} {P : Matrix S S ℝ}
    (hp : ∀ i, 0 ≤ p i) (hP : ∀ i j, 0 ≤ P i j) (r : ℝ) (n : ℕ) (w : Fin (n + 1) → S) :
    (markovBlockPMF p P n w) ^ r =
      (p (w 0)) ^ r * ∏ t : Fin n, (P (w t.castSucc) (w t.succ)) ^ r := by
  rw [markovBlockPMF_apply, Real.mul_rpow (hp _) (Finset.prod_nonneg fun t _ ↦ hP _ _),
    rpow_finset_prod _ _ _ fun t _ ↦ hP _ _]

private lemma rpow_finset_prod_of_pos_exp {ι : Type*} (s : Finset ι) (f : ι → ℝ) {r : ℝ}
    (hr : 0 < r) (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  classical
  by_cases hzero : ∃ i ∈ s, f i = 0
  · obtain ⟨i₀, hi₀s, hi₀⟩ := hzero
    have hprod : ∏ i ∈ s, f i = 0 := Finset.prod_eq_zero hi₀s hi₀
    have hrhs : ∏ i ∈ s, (f i) ^ r = 0 :=
      Finset.prod_eq_zero hi₀s (by rw [hi₀, Real.zero_rpow hr.ne'])
    rw [hprod, Real.zero_rpow hr.ne', hrhs]
  · push Not at hzero
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
        Real.mul_rpow (hf a (Finset.mem_insert_self a s))
          (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ hzero i (Finset.mem_insert_of_mem hi))]

private lemma markovBlockPMF_rpow_of_pos_exp {S : Type*} {p : S → ℝ} {P : Matrix S S ℝ}
    (hp : ∀ i, 0 ≤ p i) (hP : ∀ i j, 0 ≤ P i j) {r : ℝ} (hr : 0 < r)
    (n : ℕ) (w : Fin (n + 1) → S) :
    (markovBlockPMF p P n w) ^ r =
      (p (w 0)) ^ r * ∏ t : Fin n, (P (w t.castSucc) (w t.succ)) ^ r := by
  by_cases hp0 : p (w 0) = 0
  · simp [markovBlockPMF_apply, hp0, Real.zero_rpow hr.ne']
  · rw [markovBlockPMF_apply, Real.mul_rpow (hp _) (Finset.prod_nonneg fun t _ ↦ hP _ _),
      rpow_finset_prod_of_pos_exp _ _ hr fun t _ ↦ hP _ _]

private lemma sum_markovBlockPMF_rpow_mul_rpow_of_pos_exp {S : Type*} [Fintype S] [DecidableEq S]
    {P Q : Matrix S S ℝ} (hP : ∀ i j, 0 ≤ P i j) (hQ : ∀ i j, 0 < Q i j)
    {p q : S → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i) {r₁ : ℝ} (hr₁ : 0 < r₁)
    (r₂ : ℝ) (n : ℕ) :
    ∑ w : Fin (n + 1) → S, (markovBlockPMF p P n w) ^ r₁ * (markovBlockPMF q Q n w) ^ r₂ =
      (fun i ↦ (p i) ^ r₁ * (q i) ^ r₂) ⬝ᵥ
        ((hadamardMul (entryRpow P r₁) (entryRpow Q r₂)) ^ n *ᵥ 1) := by
  have hterm (w : Fin (n + 1) → S) :
      (markovBlockPMF p P n w) ^ r₁ * (markovBlockPMF q Q n w) ^ r₂ =
        (fun i ↦ (p i) ^ r₁ * (q i) ^ r₂) (w 0) *
          ∏ t : Fin n,
            hadamardMul (entryRpow P r₁) (entryRpow Q r₂) (w t.castSucc) (w t.succ) := by
    rw [markovBlockPMF_rpow_of_pos_exp hp hP hr₁ n w,
      markovBlockPMF_rpow (fun i ↦ (hq i).le) (fun i j ↦ (hQ i j).le) r₂ n w]
    simp only [hadamardMul_apply, entryRpow_apply, Finset.prod_mul_distrib]
    ring
  simp_rw [hterm]
  exact sum_markovWeight_eq_dotProduct_pow_mulVec_one
    (fun i ↦ (p i) ^ r₁ * (q i) ^ r₂) (hadamardMul (entryRpow P r₁) (entryRpow Q r₂)) n

private lemma sum_markovBlockPMF_rpow_of_pos_exp {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : ∀ i j, 0 ≤ P i j) {p : S → ℝ} (hp : ∀ i, 0 ≤ p i)
    {r : ℝ} (hr : 0 < r) (n : ℕ) :
    ∑ w : Fin (n + 1) → S, (markovBlockPMF p P n w) ^ r =
      (fun i ↦ (p i) ^ r) ⬝ᵥ ((entryRpow P r) ^ n *ᵥ 1) := by
  have hterm (w : Fin (n + 1) → S) :
      (markovBlockPMF p P n w) ^ r =
        (fun i ↦ (p i) ^ r) (w 0) *
          ∏ t : Fin n, (entryRpow P r) (w t.castSucc) (w t.succ) := by
    rw [markovBlockPMF_rpow_of_pos_exp hp hP hr n w]
    rfl
  simp_rw [hterm]
  exact sum_markovWeight_eq_dotProduct_pow_mulVec_one (fun i ↦ (p i) ^ r) (entryRpow P r) n

private lemma sum_markovBlockPMF_step_eq {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (f : Matrix S S ℝ) (n : ℕ) :
    ∀ (p : S → ℝ) (t : Fin n),
      ∑ w : Fin (n + 1) → S, markovBlockPMF p P n w * f (w t.castSucc) (w t.succ) =
        (p ᵥ* P ^ t.1) ⬝ᵥ (hadamardMul P f *ᵥ 1) := by
  induction n with
  | zero =>
    intro p t
    exact Fin.elim0 t
  | succ n ih =>
    intro p t
    refine Fin.cases ?_ (fun k ↦ ?_) t
    · rw [sum_fin_cons]
      have hrow (x : S) :
          ∑ w' : Fin (n + 1) → S,
              markovBlockPMF p P (n + 1) (Fin.cons x w' : Fin (n + 2) → S) *
                f ((Fin.cons x w' : Fin (n + 2) → S) (0 : Fin (n + 1)).castSucc)
                  ((Fin.cons x w' : Fin (n + 2) → S) (0 : Fin (n + 1)).succ) =
            p x * ∑ y : S, P x y * f x y := by
        have hterm (w' : Fin (n + 1) → S) :
            markovBlockPMF p P (n + 1) (Fin.cons x w' : Fin (n + 2) → S) *
                f ((Fin.cons x w' : Fin (n + 2) → S) (0 : Fin (n + 1)).castSucc)
                  ((Fin.cons x w' : Fin (n + 2) → S) (0 : Fin (n + 1)).succ) =
              p x * ((fun y ↦ P x y * f x y) (w' 0) *
                ∏ s : Fin n, P (w' s.castSucc) (w' s.succ)) := by
          rw [markovBlockPMF_apply, Fin.cons_zero, Fin.castSucc_zero, Fin.cons_zero,
            Fin.cons_succ, prod_fin_cons P x w']
          ring
        simp_rw [hterm, ← Finset.mul_sum,
          sum_markovWeight_eq_dotProduct_pow_mulVec_one (fun y ↦ P x y * f x y) P n,
          stochastic_pow_mulVec_one hP n]
        simp [dotProduct]
      simp_rw [hrow]
      simp [dotProduct, Matrix.mulVec]
    · rw [sum_fin_cons]
      have hswap :
          ∑ x : S, ∑ w' : Fin (n + 1) → S,
              markovBlockPMF p P (n + 1) (Fin.cons x w' : Fin (n + 2) → S) *
                f ((Fin.cons x w' : Fin (n + 2) → S) k.succ.castSucc)
                  ((Fin.cons x w' : Fin (n + 2) → S) k.succ.succ) =
            ∑ w' : Fin (n + 1) → S,
              markovBlockPMF (p ᵥ* P) P n w' * f (w' k.castSucc) (w' k.succ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w' _ ↦ ?_
        have hcast : k.succ.castSucc = k.castSucc.succ := Fin.ext rfl
        have hterm (x : S) :
            markovBlockPMF p P (n + 1) (Fin.cons x w' : Fin (n + 2) → S) *
                f ((Fin.cons x w' : Fin (n + 2) → S) k.succ.castSucc)
                  ((Fin.cons x w' : Fin (n + 2) → S) k.succ.succ) =
              (p x * P x (w' 0)) *
                ((∏ s : Fin n, P (w' s.castSucc) (w' s.succ)) *
                  f (w' k.castSucc) (w' k.succ)) := by
          rw [markovBlockPMF_apply, Fin.cons_zero, prod_fin_cons P x w',
            hcast, Fin.cons_succ, Fin.cons_succ]
          ring
        simp_rw [hterm, ← Finset.sum_mul, markovBlockPMF_apply]
        have hvec : ∑ x : S, p x * P x (w' 0) = (p ᵥ* P) (w' 0) := by
          simp [Matrix.vecMul, dotProduct]
        rw [hvec, mul_assoc]
      rw [hswap, ih (p ᵥ* P) k, Matrix.vecMul_vecMul, ← pow_succ']
      simp

/-- Finite-block Shannon cross-entropy formula for Markov sources. -/
theorem discreteShannonCrossEntropy_markovBlockPMF {S : Type*} [Fintype S] [DecidableEq S]
    {P Q : Matrix S S ℝ} (hP : IsStochasticMatrix P) (hQ_pos : ∀ i j, 0 < Q i j)
    (p : S → ℝ) {q : S → ℝ} (hq_pos : ∀ i, 0 < q i) (n : ℕ) :
    discreteShannonCrossEntropy (markovBlockPMF p P n) (markovBlockPMF q Q n) =
      discreteShannonCrossEntropy p q -
        ∑ t ∈ Finset.range n, (p ᵥ* P ^ t) ⬝ᵥ (hadamardMul P (entryLog Q) *ᵥ 1) := by
  rw [discreteShannonCrossEntropy_def, discreteShannonCrossEntropy_def]
  have hlog : ∀ w : Fin (n + 1) → S,
      markovBlockPMF p P n w * Real.log (markovBlockPMF q Q n w) =
        markovBlockPMF p P n w * Real.log (q (w 0)) +
          ∑ t : Fin n,
            markovBlockPMF p P n w * (entryLog Q) (w t.castSucc) (w t.succ) := fun w ↦ by
    rw [log_markovBlockPMF hq_pos hQ_pos n w, mul_add, Finset.mul_sum]
    rfl
  simp_rw [hlog, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  have hinit :
      ∑ w : Fin (n + 1) → S, markovBlockPMF p P n w * Real.log (q (w 0)) =
        ∑ i : S, p i * Real.log (q i) := by
    have hrewrite :
        ∑ w : Fin (n + 1) → S, markovBlockPMF p P n w * Real.log (q (w 0)) =
          ∑ w : Fin (n + 1) → S,
            (fun i ↦ p i * Real.log (q i)) (w 0) *
              ∏ t : Fin n, P (w t.castSucc) (w t.succ) := by
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [markovBlockPMF_apply]
      ring
    rw [hrewrite, sum_markovWeight_eq_dotProduct_pow_mulVec_one (fun i ↦ p i * Real.log (q i)) P n,
      stochastic_pow_mulVec_one hP n]
    simp [dotProduct]
  have hsteps :
      ∑ t : Fin n, ∑ w : Fin (n + 1) → S,
          markovBlockPMF p P n w * (entryLog Q) (w t.castSucc) (w t.succ) =
        ∑ t ∈ Finset.range n, (p ᵥ* P ^ t) ⬝ᵥ (hadamardMul P (entryLog Q) *ᵥ 1) := by
    have hcongr :
        ∑ t : Fin n, ∑ w : Fin (n + 1) → S,
            markovBlockPMF p P n w * (entryLog Q) (w t.castSucc) (w t.succ) =
          ∑ t : Fin n, (p ᵥ* P ^ t.1) ⬝ᵥ (hadamardMul P (entryLog Q) *ᵥ 1) :=
      Finset.sum_congr rfl fun t _ ↦ sum_markovBlockPMF_step_eq hP (entryLog Q) n p t
    rw [hcongr, Fin.sum_univ_eq_sum_range
      (fun t ↦ (p ᵥ* P ^ t) ⬝ᵥ (hadamardMul P (entryLog Q) *ᵥ 1)) n]
  rw [hinit, hsteps, neg_add, sub_eq_add_neg]

/-- Stationary finite-block Shannon cross-entropy formula for arbitrary stochastic `P` when `p`
is stationary (`IsStationaryMeasure P p`). -/
theorem discreteShannonCrossEntropy_markovBlockPMF_of_isStationary {S : Type*} [Fintype S]
    {P Q : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    (hQ_pos : ∀ i j, 0 < Q i j) {p q : S → ℝ} (hstat : IsStationaryMeasure P p)
    (hq_pos : ∀ i, 0 < q i) (n : ℕ) :
    discreteShannonCrossEntropy (markovBlockPMF p P n) (markovBlockPMF q Q n) =
      discreteShannonCrossEntropy p q -
        (n : ℝ) * (p ⬝ᵥ (hadamardMul P (entryLog Q) *ᵥ 1)) := by
  classical
  rw [discreteShannonCrossEntropy_markovBlockPMF hP hQ_pos p hq_pos n]
  have hpow (t : ℕ) : p ᵥ* P ^ t = p := by
    induction t with
    | zero => simp
    | succ t ih => rw [pow_succ, ← Matrix.vecMul_vecMul, ih, hstat]
  simp_rw [hpow, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Finite-block matrix representation for the Rényi cross-entropy sum
`∑ w, p_n(w) * q_n(w) ^ r`. -/
theorem sum_markovBlockPMF_mul_rpow {S : Type*} [Fintype S] [DecidableEq S]
    (P : Matrix S S ℝ) {Q : Matrix S S ℝ} (hQ : ∀ i j, 0 ≤ Q i j)
    (p : S → ℝ) {q : S → ℝ} (hq : ∀ i, 0 ≤ q i) (r : ℝ) (n : ℕ) :
    ∑ w : Fin (n + 1) → S, markovBlockPMF p P n w * (markovBlockPMF q Q n w) ^ r =
      (fun i ↦ p i * (q i) ^ r) ⬝ᵥ ((hadamardMul P (entryRpow Q r)) ^ n *ᵥ 1) := by
  have hterm (w : Fin (n + 1) → S) :
      markovBlockPMF p P n w * (markovBlockPMF q Q n w) ^ r =
        (fun i ↦ p i * (q i) ^ r) (w 0) *
          ∏ t : Fin n, hadamardMul P (entryRpow Q r) (w t.castSucc) (w t.succ) := by
    rw [markovBlockPMF_apply, markovBlockPMF_rpow hq hQ r n w]
    simp only [hadamardMul_apply, entryRpow_apply, Finset.prod_mul_distrib]
    ring
  simp_rw [hterm]
  exact sum_markovWeight_eq_dotProduct_pow_mulVec_one
    (fun i ↦ p i * (q i) ^ r) (hadamardMul P (entryRpow Q r)) n

/-- Finite-block matrix representation for the Rényi divergence sum
`∑ w, p_n(w) ^ r₁ * q_n(w) ^ r₂`. -/
theorem sum_markovBlockPMF_rpow_mul_rpow {S : Type*} [Fintype S] [DecidableEq S]
    {P Q : Matrix S S ℝ} (hP : ∀ i j, 0 ≤ P i j) (hQ : ∀ i j, 0 ≤ Q i j)
    {p q : S → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (r₁ r₂ : ℝ) (n : ℕ) :
    ∑ w : Fin (n + 1) → S, (markovBlockPMF p P n w) ^ r₁ * (markovBlockPMF q Q n w) ^ r₂ =
      (fun i ↦ (p i) ^ r₁ * (q i) ^ r₂) ⬝ᵥ
        ((hadamardMul (entryRpow P r₁) (entryRpow Q r₂)) ^ n *ᵥ 1) := by
  have hterm (w : Fin (n + 1) → S) :
      (markovBlockPMF p P n w) ^ r₁ * (markovBlockPMF q Q n w) ^ r₂ =
        (fun i ↦ (p i) ^ r₁ * (q i) ^ r₂) (w 0) *
          ∏ t : Fin n,
            hadamardMul (entryRpow P r₁) (entryRpow Q r₂) (w t.castSucc) (w t.succ) := by
    rw [markovBlockPMF_rpow hp hP r₁ n w, markovBlockPMF_rpow hq hQ r₂ n w]
    simp only [hadamardMul_apply, entryRpow_apply, Finset.prod_mul_distrib]
    ring
  simp_rw [hterm]
  exact sum_markovWeight_eq_dotProduct_pow_mulVec_one
    (fun i ↦ (p i) ^ r₁ * (q i) ^ r₂) (hadamardMul (entryRpow P r₁) (entryRpow Q r₂)) n

/-- Finite-block matrix representation for the Rényi entropy sum `∑ w, p_n(w) ^ r`. -/
theorem sum_markovBlockPMF_rpow {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : ∀ i j, 0 ≤ P i j) {p : S → ℝ} (hp : ∀ i, 0 ≤ p i)
    (r : ℝ) (n : ℕ) :
    ∑ w : Fin (n + 1) → S, (markovBlockPMF p P n w) ^ r =
      (fun i ↦ (p i) ^ r) ⬝ᵥ ((entryRpow P r) ^ n *ᵥ 1) := by
  have hterm (w : Fin (n + 1) → S) :
      (markovBlockPMF p P n w) ^ r =
        (fun i ↦ (p i) ^ r) (w 0) *
          ∏ t : Fin n, (entryRpow P r) (w t.castSucc) (w t.succ) := by
    rw [markovBlockPMF_rpow hp hP r n w]
    rfl
  simp_rw [hterm]
  exact sum_markovWeight_eq_dotProduct_pow_mulVec_one (fun i ↦ (p i) ^ r) (entryRpow P r) n

end FiniteBlockIdentities

section AsymptoticRates

private lemma stochastic_exists_pos_in_row {S : Type*} [Fintype S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (i : S) : ∃ j : S, 0 < P i j := by
  by_contra! hle
  have hzero : ∀ j : S, P i j = 0 := fun j ↦ le_antisymm (hle j) (hP.nonneg i j)
  have hsum : ∑ j : S, P i j = 0 := Finset.sum_eq_zero fun j _ ↦ hzero j
  linarith [hP.row_sum i]

private lemma tendsto_nat_div_add_one :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
  have hlim : Tendsto (fun n : ℕ ↦ 1 - ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1))
  rw [sub_zero] at hlim
  refine hlim.congr fun n ↦ ?_
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [Nat.cast_add, Nat.cast_one]
  field_simp [hn1]
  ring

/-- **Table 4 Shannon cross-entropy rate (unichain source)**: for any finite unichain `P`, any
initial distribution `p`, entrywise positive `Q`, and positive `q`, the normalized block Shannon
cross-entropy converges to `-(hP.stationary ⬝ᵥ (hadamardMul P (entryLog Q) *ᵥ 1))`. -/
theorem markov_shannonCrossEntropyRate_of_isUnichain {S : Type*} [Fintype S] [DecidableEq S]
    {P Q : Matrix S S ℝ} {p q : S → ℝ} (hP : P.IsUnichain) (hp : IsProbDist p)
    (hQ_pos : ∀ i j, 0 < Q i j) (hq_pos : ∀ i, 0 < q i) :
    Tendsto
      (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ *
        discreteShannonCrossEntropy (markovBlockPMF p P n) (markovBlockPMF q Q n))
      atTop (𝓝 (-(hP.stationary ⬝ᵥ (hadamardMul P (entryLog Q) *ᵥ 1)))) := by
  set v : S → ℝ := hadamardMul P (entryLog Q) *ᵥ 1
  have hcesaro := hP.tendsto_cesaro_vecMul_pow_of_isProbDist hp
  have hdot :
      Tendsto (fun n : ℕ ↦ ((1 / (n : ℝ)) • ∑ t ∈ Finset.range n, p ᵥ* P ^ t) ⬝ᵥ v)
        atTop (𝓝 (hP.stationary ⬝ᵥ v)) := by
    have hcoord (i : S) :
        Tendsto (fun n : ℕ ↦ ((1 / (n : ℝ)) • ∑ t ∈ Finset.range n, p ᵥ* P ^ t) i * v i)
          atTop (𝓝 (hP.stationary i * v i)) :=
      (tendsto_pi_nhds.mp hcesaro i).mul_const (v i)
    exact tendsto_finsetSum Finset.univ fun i _ ↦ hcoord i
  have havg :
      Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ t ∈ Finset.range n, (p ᵥ* P ^ t) ⬝ᵥ v)
        atTop (𝓝 (hP.stationary ⬝ᵥ v)) := by
    have hmul := tendsto_nat_div_add_one.mul hdot
    rw [one_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hid :
        ((1 / (n : ℝ)) • ∑ t ∈ Finset.range n, p ᵥ* P ^ t) ⬝ᵥ v =
          (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, (p ᵥ* P ^ t) ⬝ᵥ v := by
      simp only [dotProduct, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, one_div,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hid]
    field_simp [hn0, hn1]
  have hinit :
      Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * discreteShannonCrossEntropy p q)
        atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).mul_const
      (discreteShannonCrossEntropy p q)
  have hdiff := hinit.sub havg
  rw [zero_sub] at hdiff
  refine hdiff.congr fun n ↦ ?_
  rw [discreteShannonCrossEntropy_markovBlockPMF hP.isStochasticMatrix hQ_pos p hq_pos n,
    mul_sub]

/-- **Table 4 Shannon cross-entropy rate (arbitrary stochastic `P` with stationary initial `p`)**:
without requiring `P` to be unichain, if `p` is stationary for `P`, the normalized block Shannon
cross-entropy converges to `-(p ⬝ᵥ (hadamardMul P (entryLog Q) *ᵥ 1))`. -/
theorem markov_shannonCrossEntropyRate_of_isStationary {S : Type*} [Fintype S]
    {P Q : Matrix S S ℝ} {p q : S → ℝ} (hP : IsStochasticMatrix P)
    (hstat : IsStationaryMeasure P p) (hQ_pos : ∀ i j, 0 < Q i j) (hq_pos : ∀ i, 0 < q i) :
    Tendsto
      (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ *
        discreteShannonCrossEntropy (markovBlockPMF p P n) (markovBlockPMF q Q n))
      atTop (𝓝 (-(p ⬝ᵥ (hadamardMul P (entryLog Q) *ᵥ 1)))) := by
  set L : ℝ := p ⬝ᵥ (hadamardMul P (entryLog Q) *ᵥ 1)
  have hinit :
      Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * discreteShannonCrossEntropy p q)
        atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).mul_const
      (discreteShannonCrossEntropy p q)
  have hrate :
      Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * ((n : ℝ) * L)) atTop (𝓝 L) := by
    have hmul := tendsto_nat_div_add_one.mul_const L
    rw [one_mul] at hmul
    refine hmul.congr fun n ↦ ?_
    ring
  have hdiff := hinit.sub hrate
  rw [zero_sub] at hdiff
  refine hdiff.congr fun n ↦ ?_
  rw [discreteShannonCrossEntropy_markovBlockPMF_of_isStationary hP hQ_pos hstat hq_pos n,
    mul_sub]

/-- **Table 4 Rényi cross-entropy rate (`max(λ^*, λ_*)` form)**: for `α ≠ 1`, arbitrary
stochastic `P`, entrywise positive `Q`, and positive `p, q`, the normalized block Rényi
cross-entropy converges to `(1 - α)⁻¹ * log (max λ^* λ_*)` for
`R = P ⊙ Q ^ (α - 1)`. -/
theorem markov_renyiCrossEntropyRate_eq_max {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    {α : ℝ} (hα : α ≠ 1) {P Q : Matrix S S ℝ} {p q : S → ℝ}
    (hP : IsStochasticMatrix P) (hQ_pos : ∀ i j, 0 < Q i j)
    (hp_pos : ∀ i, 0 < p i) (hq_pos : ∀ i, 0 < q i) :
    Tendsto
      (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ *
        discreteRenyiCrossEntropy α (markovBlockPMF p P n) (markovBlockPMF q Q n))
      atTop
      (𝓝 ((1 - α)⁻¹ * Real.log (max
        (hadamardMul P (entryRpow Q (α - 1))).selfCommMaxPerronRoot
        (hadamardMul P (entryRpow Q (α - 1))).inessentialReachMaxPerronRoot))) := by
  set R : Matrix S S ℝ := hadamardMul P (entryRpow Q (α - 1))
  set s : S → ℝ := fun i ↦ p i * (q i) ^ (α - 1)
  have hR_nn : ∀ i j, 0 ≤ R i j := fun i j ↦
    mul_nonneg (hP.nonneg i j) (Real.rpow_pos_of_pos (hQ_pos i j) _).le
  have hR_row : ∀ i, ∃ j, 0 < R i j := fun i ↦ by
    obtain ⟨j, hj⟩ := stochastic_exists_pos_in_row hP i
    exact ⟨j, mul_pos hj (Real.rpow_pos_of_pos (hQ_pos i j) _)⟩
  have hρ : 0 < R.perronRoot := Matrix.perronRoot_pos_of_row_pos hR_nn hR_row
  have hs_pos : ∀ i, 0 < s i := fun i ↦
    mul_pos (hp_pos i) (Real.rpow_pos_of_pos (hq_pos i) _)
  have hgrow := (Matrix.tendsto_inv_mul_log_dotProduct_pow_mulVec_one hR_nn hρ hs_pos).comp
    (tendsto_add_atTop_nat 1)
  have hlim := hgrow.const_mul (1 - α)⁻¹
  refine hlim.congr fun n ↦ ?_
  dsimp only [Function.comp_def]
  rw [Nat.add_sub_cancel, discreteRenyiCrossEntropy_of_ne_one hα,
    sum_markovBlockPMF_mul_rpow P (fun i j ↦ (hQ_pos i j).le) p (fun i ↦ (hq_pos i).le)]
  ring

/-- **Table 4 Rényi cross-entropy rate (`perronRoot` form)**: equivalent characterization in terms
of `Matrix.perronRoot (hadamardMul P (entryRpow Q (α - 1)))`. -/
theorem markov_renyiCrossEntropyRate {S : Type*} [Fintype S] [Nonempty S]
    {α : ℝ} (hα : α ≠ 1) {P Q : Matrix S S ℝ} {p q : S → ℝ}
    (hP : IsStochasticMatrix P) (hQ_pos : ∀ i j, 0 < Q i j)
    (hp_pos : ∀ i, 0 < p i) (hq_pos : ∀ i, 0 < q i) :
    Tendsto
      (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ *
        discreteRenyiCrossEntropy α (markovBlockPMF p P n) (markovBlockPMF q Q n))
      atTop
      (𝓝 ((1 - α)⁻¹ * Real.log (Matrix.perronRoot (hadamardMul P (entryRpow Q (α - 1)))))) := by
  classical
  have hR_nn : ∀ i j, 0 ≤ hadamardMul P (entryRpow Q (α - 1)) i j := fun i j ↦
    mul_nonneg (hP.nonneg i j) (Real.rpow_pos_of_pos (hQ_pos i j) _).le
  rw [← Matrix.perronRoot_eq_max_selfComm_inessentialReach hR_nn]
  exact markov_renyiCrossEntropyRate_eq_max hα hP hQ_pos hp_pos hq_pos

/-- **Table 4 Natural Rényi cross-entropy rate (`max(λ^*, λ_*)` form)**: for `0 < α`, `α ≠ 1`,
arbitrary stochastic `P`, entrywise positive `Q`, and positive `p, q`, the normalized block Natural
Rényi cross-entropy converges to `(α - 1)⁻¹ * log (λ(P ^ α ⊙ Q ^ (1 - α)) / λ(P ^ α))`
with each `λ` written as `max(λ^*, λ_*)`. -/
theorem markov_naturalRenyiCrossEntropyRate_eq_max {S : Type*} [Fintype S] [DecidableEq S]
    [Nonempty S] {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) {P Q : Matrix S S ℝ} {p q : S → ℝ}
    (hP : IsStochasticMatrix P) (hQ_pos : ∀ i j, 0 < Q i j)
    (hp_pos : ∀ i, 0 < p i) (hq_pos : ∀ i, 0 < q i) :
    Tendsto
      (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ *
        discreteNaturalRenyiCrossEntropy α
          (markovBlockPMF p P n) (markovBlockPMF q Q n))
      atTop
      (𝓝 ((α - 1)⁻¹ * Real.log
        (max
          (hadamardMul (entryRpow P α) (entryRpow Q (1 - α))).selfCommMaxPerronRoot
          (hadamardMul (entryRpow P α) (entryRpow Q (1 - α))).inessentialReachMaxPerronRoot /
        max
          (entryRpow P α).selfCommMaxPerronRoot
          (entryRpow P α).inessentialReachMaxPerronRoot))) := by
  set R_D : Matrix S S ℝ := hadamardMul (entryRpow P α) (entryRpow Q (1 - α))
  set R_H : Matrix S S ℝ := entryRpow P α
  set s_D : S → ℝ := fun i ↦ (p i) ^ α * (q i) ^ (1 - α)
  set s_H : S → ℝ := fun i ↦ (p i) ^ α
  have hRD_nn : ∀ i j, 0 ≤ R_D i j := fun i j ↦
    mul_nonneg (Real.rpow_nonneg (hP.nonneg i j) α)
      (Real.rpow_pos_of_pos (hQ_pos i j) _).le
  have hRH_nn : ∀ i j, 0 ≤ R_H i j := fun i j ↦
    Real.rpow_nonneg (hP.nonneg i j) α
  have hRD_row : ∀ i, ∃ j, 0 < R_D i j := fun i ↦ by
    obtain ⟨j, hj⟩ := stochastic_exists_pos_in_row hP i
    exact ⟨j, mul_pos (Real.rpow_pos_of_pos hj α) (Real.rpow_pos_of_pos (hQ_pos i j) _)⟩
  have hRH_row : ∀ i, ∃ j, 0 < R_H i j := fun i ↦ by
    obtain ⟨j, hj⟩ := stochastic_exists_pos_in_row hP i
    exact ⟨j, Real.rpow_pos_of_pos hj α⟩
  have hρD : 0 < R_D.perronRoot := Matrix.perronRoot_pos_of_row_pos hRD_nn hRD_row
  have hρH : 0 < R_H.perronRoot := Matrix.perronRoot_pos_of_row_pos hRH_nn hRH_row
  have hsD_pos : ∀ i, 0 < s_D i := fun i ↦
    mul_pos (Real.rpow_pos_of_pos (hp_pos i) α) (Real.rpow_pos_of_pos (hq_pos i) _)
  have hsH_pos : ∀ i, 0 < s_H i := fun i ↦ Real.rpow_pos_of_pos (hp_pos i) α
  have hlimD := (Matrix.tendsto_inv_mul_log_dotProduct_pow_mulVec_one hRD_nn hρD hsD_pos).comp
    (tendsto_add_atTop_nat 1)
  have hlimH := (Matrix.tendsto_inv_mul_log_dotProduct_pow_mulVec_one hRH_nn hρH hsH_pos).comp
    (tendsto_add_atTop_nat 1)
  have hdiff := (hlimD.sub hlimH).const_mul (α - 1)⁻¹
  have hmaxD : max R_D.selfCommMaxPerronRoot R_D.inessentialReachMaxPerronRoot = R_D.perronRoot :=
    Matrix.perronRoot_eq_max_selfComm_inessentialReach hRD_nn
  have hmaxH : max R_H.selfCommMaxPerronRoot R_H.inessentialReachMaxPerronRoot = R_H.perronRoot :=
    Matrix.perronRoot_eq_max_selfComm_inessentialReach hRH_nn
  rw [← Real.log_div (hmaxD.symm ▸ hρD).ne' (hmaxH.symm ▸ hρH).ne'] at hdiff
  refine hdiff.congr fun n ↦ ?_
  dsimp only [Function.comp_def]
  rw [Nat.add_sub_cancel, discreteNaturalRenyiCrossEntropy_def, discreteRenyiDiv_of_ne_one hα1,
    discreteRenyiEntropy_of_ne_one hα1,
    sum_markovBlockPMF_rpow_mul_rpow_of_pos_exp hP.nonneg hQ_pos
      (fun i ↦ (hp_pos i).le) hq_pos hα0,
    sum_markovBlockPMF_rpow_of_pos_exp hP.nonneg (fun i ↦ (hp_pos i).le) hα0]
  have hsign : (1 - α)⁻¹ = -(α - 1)⁻¹ := by
    have hα1' : α - 1 ≠ 0 := sub_ne_zero.mpr hα1
    have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα1.symm
    field_simp [hα1', h1α]
    ring
  rw [hsign]
  ring

/-- **Table 4 Natural Rényi cross-entropy rate (`perronRoot` form)**: equivalent characterization
in terms of `Matrix.perronRoot`. -/
theorem markov_naturalRenyiCrossEntropyRate {S : Type*} [Fintype S] [Nonempty S]
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) {P Q : Matrix S S ℝ} {p q : S → ℝ}
    (hP : IsStochasticMatrix P) (hQ_pos : ∀ i j, 0 < Q i j)
    (hp_pos : ∀ i, 0 < p i) (hq_pos : ∀ i, 0 < q i) :
    Tendsto
      (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ *
        discreteNaturalRenyiCrossEntropy α
          (markovBlockPMF p P n) (markovBlockPMF q Q n))
      atTop
      (𝓝 ((α - 1)⁻¹ * Real.log
        (Matrix.perronRoot (hadamardMul (entryRpow P α) (entryRpow Q (1 - α))) /
          Matrix.perronRoot (entryRpow P α)))) := by
  classical
  have hRD_nn : ∀ i j, 0 ≤ hadamardMul (entryRpow P α) (entryRpow Q (1 - α)) i j :=
    fun i j ↦ mul_nonneg (Real.rpow_nonneg (hP.nonneg i j) α)
      (Real.rpow_pos_of_pos (hQ_pos i j) _).le
  have hRH_nn : ∀ i j, 0 ≤ entryRpow P α i j := fun i j ↦
    Real.rpow_nonneg (hP.nonneg i j) α
  rw [← Matrix.perronRoot_eq_max_selfComm_inessentialReach hRD_nn,
    ← Matrix.perronRoot_eq_max_selfComm_inessentialReach hRH_nn]
  exact markov_naturalRenyiCrossEntropyRate_eq_max hα0 hα1 hP hQ_pos hp_pos hq_pos

private lemma prefixLaw_real_eq_markovBlockPMF {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {p : S → ℝ} (hp : IsProbDist p)
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (n : ℕ) :
    (fun w : Fin (n + 1) → S ↦
      (TauCeti.Probability.prefixLaw
        (TauCeti.Probability.markovChainLaw hp.toPMF.toMeasure
          (Matrix.rowStochastic.toKernel hP.toRowStochastic))
        (fun i x ↦ x i) (n + 1) {w}).toReal) = markovBlockPMF p P n :=
  funext fun w ↦ (markovBlockPMF_eq_prefixLaw_real hp hP n w).symm

/-- **Table 4 Shannon cross-entropy rate via `markovChainLaw` prefix laws** (unichain `P`). -/
theorem markovChainLaw_shannonCrossEntropyRate_of_isUnichain
    {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {P Q : Matrix S S ℝ} {p q : S → ℝ} (hP : P.IsUnichain) (hp : IsProbDist p)
    (hq : IsProbDist q) (hQ : IsStochasticMatrix Q)
    (hQ_pos : ∀ i j, 0 < Q i j) (hq_pos : ∀ i, 0 < q i) :
    let μP := TauCeti.Probability.markovChainLaw hp.toPMF.toMeasure
      (Matrix.rowStochastic.toKernel hP.isStochasticMatrix.toRowStochastic)
    let μQ := TauCeti.Probability.markovChainLaw hq.toPMF.toMeasure
      (Matrix.rowStochastic.toKernel hQ.toRowStochastic)
    Tendsto
      (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ *
        discreteShannonCrossEntropy
          (fun w : Fin (n + 1) → S ↦
            (TauCeti.Probability.prefixLaw μP (fun i x ↦ x i) (n + 1) {w}).toReal)
          (fun w : Fin (n + 1) → S ↦
            (TauCeti.Probability.prefixLaw μQ (fun i x ↦ x i) (n + 1) {w}).toReal))
      atTop (𝓝 (-(hP.stationary ⬝ᵥ (hadamardMul P (entryLog Q) *ᵥ 1)))) := by
  refine (markov_shannonCrossEntropyRate_of_isUnichain hP hp hQ_pos hq_pos).congr fun n ↦ ?_
  rw [prefixLaw_real_eq_markovBlockPMF hp hP.isStochasticMatrix n,
    prefixLaw_real_eq_markovBlockPMF hq hQ n]

/-- **Table 4 Rényi cross-entropy rate via `markovChainLaw` prefix laws**. -/
theorem markovChainLaw_renyiCrossEntropyRate
    {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    {α : ℝ} (hα : α ≠ 1) {P Q : Matrix S S ℝ} {p q : S → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q)
    (hP : IsStochasticMatrix P) (hQ : IsStochasticMatrix Q)
    (hQ_pos : ∀ i j, 0 < Q i j) (hp_pos : ∀ i, 0 < p i) (hq_pos : ∀ i, 0 < q i) :
    let μP := TauCeti.Probability.markovChainLaw hp.toPMF.toMeasure
      (Matrix.rowStochastic.toKernel hP.toRowStochastic)
    let μQ := TauCeti.Probability.markovChainLaw hq.toPMF.toMeasure
      (Matrix.rowStochastic.toKernel hQ.toRowStochastic)
    Tendsto
      (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ *
        discreteRenyiCrossEntropy α
          (fun w : Fin (n + 1) → S ↦
            (TauCeti.Probability.prefixLaw μP (fun i x ↦ x i) (n + 1) {w}).toReal)
          (fun w : Fin (n + 1) → S ↦
            (TauCeti.Probability.prefixLaw μQ (fun i x ↦ x i) (n + 1) {w}).toReal))
      atTop
      (𝓝 ((1 - α)⁻¹ * Real.log (Matrix.perronRoot (hadamardMul P (entryRpow Q (α - 1)))))) := by
  refine (markov_renyiCrossEntropyRate hα hP hQ_pos hp_pos hq_pos).congr fun n ↦ ?_
  rw [prefixLaw_real_eq_markovBlockPMF hp hP n, prefixLaw_real_eq_markovBlockPMF hq hQ n]

/-- **Table 4 Natural Rényi cross-entropy rate via `markovChainLaw` prefix laws**. -/
theorem markovChainLaw_naturalRenyiCrossEntropyRate
    {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) {P Q : Matrix S S ℝ} {p q : S → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q)
    (hP : IsStochasticMatrix P) (hQ : IsStochasticMatrix Q)
    (hQ_pos : ∀ i j, 0 < Q i j) (hp_pos : ∀ i, 0 < p i) (hq_pos : ∀ i, 0 < q i) :
    let μP := TauCeti.Probability.markovChainLaw hp.toPMF.toMeasure
      (Matrix.rowStochastic.toKernel hP.toRowStochastic)
    let μQ := TauCeti.Probability.markovChainLaw hq.toPMF.toMeasure
      (Matrix.rowStochastic.toKernel hQ.toRowStochastic)
    Tendsto
      (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ *
        discreteNaturalRenyiCrossEntropy α
          (fun w : Fin (n + 1) → S ↦
            (TauCeti.Probability.prefixLaw μP (fun i x ↦ x i) (n + 1) {w}).toReal)
          (fun w : Fin (n + 1) → S ↦
            (TauCeti.Probability.prefixLaw μQ (fun i x ↦ x i) (n + 1) {w}).toReal))
      atTop
      (𝓝 ((α - 1)⁻¹ * Real.log
        (Matrix.perronRoot (hadamardMul (entryRpow P α) (entryRpow Q (1 - α))) /
          Matrix.perronRoot (entryRpow P α)))) := by
  refine (markov_naturalRenyiCrossEntropyRate hα0 hα1 hP hQ_pos hp_pos hq_pos).congr
    fun n ↦ ?_
  rw [prefixLaw_real_eq_markovBlockPMF hp hP n, prefixLaw_real_eq_markovBlockPMF hq hQ n]

end AsymptoticRates

section NonVacuityWitness

/-- Jointly satisfies every hypothesis of the unichain Shannon, Rényi, and Natural Rényi
Markov cross-entropy rate theorems on a reducible non-irreducible `Fin 2` unichain (`P =
absorbentUnichainFinTwo`) paired with the strictly positive uniform transition matrix `Q = 1/2`. -/
theorem markovCrossEntropyRate_nonvacuity_fin_two :
    ∃ (P Q : Matrix (Fin 2) (Fin 2) ℝ) (p q : Fin 2 → ℝ),
      P.IsUnichain ∧ ¬ P.IsIrreducible ∧ IsProbDist p ∧
        IsStochasticMatrix Q ∧ (∀ i j, 0 < Q i j) ∧ (∀ i, 0 < p i) ∧ (∀ i, 0 < q i) := by
  refine ⟨Matrix.absorbentUnichainFinTwo, Matrix.of (fun _ _ : Fin 2 ↦ (1 / 2 : ℝ)),
    fun _ ↦ 1 / 2, fun _ ↦ 1 / 2, Matrix.isUnichain_absorbentUnichainFinTwo,
    Matrix.not_isIrreducible_absorbentUnichainFinTwo, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isProbDist_iff]
    exact ⟨fun _ ↦ by norm_num, by norm_num [Fin.sum_univ_two]⟩
  · rw [isStochasticMatrix_iff]
    exact ⟨fun _ _ ↦ by norm_num, fun _ ↦ by norm_num [Fin.sum_univ_two]⟩
  · intro _ _; norm_num
  · intro _; norm_num
  · intro _; norm_num

end NonVacuityWitness

end Papers.arxiv_2208_06983
