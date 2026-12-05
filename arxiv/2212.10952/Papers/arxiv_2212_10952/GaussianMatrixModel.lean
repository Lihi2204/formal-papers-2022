module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Alexandrov, "On W-operators and
   superintegrability for dessins d'enfant", arXiv:2212.10952 (v1),
   https://arxiv.org/abs/2212.10952, DOI: https://doi.org/10.1140/epjc/s10052-023-11308-1.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.ClassicalGroups.MatrixSchur
public import PaperLib.RepresentationTheory.Symmetric.GelfandTsetlin
public import Papers.arxiv_2212_10952.GaussianWick
public import Papers.arxiv_2212_10952.SymmetricTime

import PaperLib.RepresentationTheory.Symmetric.Branching
import PaperLib.RepresentationTheory.Symmetric.JucysMurphy
import PaperLib.RepresentationTheory.SymmetricGroup.JucysMurphy
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import TauCeti.Analysis.Matrix.Normal
import TauCeti.GroupTheory.Perm.OrbitCount.Basic
import TauCeti.GroupTheory.Perm.Partition
import TauCeti.GroupTheory.Perm.SumCongr
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.PolynomialFunctions.Unitary
import TauCeti.Probability.Density
import TauCeti.RepresentationTheory.CharacterTable.CentralCharacter
import TauCeti.RepresentationTheory.CharacterTable.ClassSum.Representation
import TauCeti.RepresentationTheory.Symmetric.ClassSize
import TauCeti.RepresentationTheory.Symmetric.FrobeniusCharacteristic
import TauCeti.RepresentationTheory.Symmetric.Specht.Orthogonality
import TauCeti.RingTheory.MvPolynomial.Symmetric.PowerSum.Basic

/-!
# 1-Matrix Gaussian Hermitian Model and Superintegrability (Eq. (17))

Formalizes the cycle-trace power sums `cycleTrace σ A`, Frobenius's matrix Schur expansion, the
GUE cycle-trace Wick formula via fixed-point-free involutions `FPFI d`, the Jucys--Murphy
orbit-count identity and Gelfand--Tsetlin trace evaluation, the FPFI central sum, the exact 1-matrix
GUE superintegrability theorem (Eq. (17) of `MM.tex`), the Hermitian Lebesgue density
`gaussianMatrixMeasure_eq_withDensity_trace`, and the generating-series match with `zPartFun ℂ N 2`.

## Main declarations

* `Papers.arxiv_2212_10952.cycleTrace`, `Papers.arxiv_2212_10952.cycleTrace_diagonal`,
  `Papers.arxiv_2212_10952.cycleTrace_conj_unitary`,
  `Papers.arxiv_2212_10952.cycleTrace_eq_sum_schurPoly`,
  `Papers.arxiv_2212_10952.factorial_mul_schurPoly_eq_sum_cycleTrace`,
  `Papers.arxiv_2212_10952.cycleTrace_eq_prod_cycleFactorsFinset`: cycle-trace invariants and
  Frobenius--Schur matrix decomposition.
* `Papers.arxiv_2212_10952.integrable_cycleTrace_gueMat`,
  `Papers.arxiv_2212_10952.integral_cycleTrace_gueMat`: GUE cycle-trace Wick contraction formula.
* `Papers.arxiv_2212_10952.prod_add_jucysMurphy_eq_sum_orbitCount`,
  `Papers.arxiv_2212_10952.sum_orbitCount_mul_spechtChar`,
  `Papers.arxiv_2212_10952.sum_fpfi_spechtChar`: Jucys--Murphy product expansion and central
  character evaluations on `FPFI d`.
* `Papers.arxiv_2212_10952.integrable_schurPoly_gueMat`,
  `Papers.arxiv_2212_10952.integral_schurPoly_gueMat`: exact GUE superintegrability (Eq. (17)):
  `𝔼[s_λ(Φ)] = ([N]^λ) · s_λ(δ_{k,2})`.
* `Papers.arxiv_2212_10952.gaussianMatrixMeasure_eq_withDensity_trace`,
  `Papers.arxiv_2212_10952.integral_schurPoly_exp_neg_half_trace_sq`,
  `Papers.arxiv_2212_10952.sum_integral_schurPoly_mul_coeff_eq_coeff_zPartFun`: flat
  Hermitian measure equivalence and generating-series identity for `zPartFun ℂ N 2`.

## Source correspondence

`MM.tex` (`arXiv:2212.10952v1`), Section 3: Eq. (17) and
the Gaussian Hermitian matrix model for $Z_{-2}({\bf t})$.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_10952

open Complex Finset MeasureTheory Matrix ProbabilityTheory TauCeti
open scoped BigOperators ENNReal Matrix MonoidAlgebra Nat Real

private lemma continuous_finset_sum_mm {α ι M : Type*} [TopologicalSpace α] [TopologicalSpace M]
    [AddCommMonoid M] [ContinuousAdd M] (s : Finset ι) (f : ι → α → M)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### 1. Cycle traces and Frobenius--Schur expansions -/

section CycleTrace

/-- Cycle-trace polynomial invariant `∑_{i : Fin d → Fin N} ∏_r A_{i(r), i(σ r)}`. -/
def cycleTrace {d N : ℕ} (σ : Equiv.Perm (Fin d)) (A : Matrix (Fin N) (Fin N) ℂ) : ℂ :=
  ∑ i : Fin d → Fin N, ∏ r : Fin d, A (i r) (i (σ r))

theorem cycleTrace_def {d N : ℕ} (σ : Equiv.Perm (Fin d)) (A : Matrix (Fin N) (Fin N) ℂ) :
    cycleTrace σ A = ∑ i : Fin d → Fin N, ∏ r : Fin d, A (i r) (i (σ r)) := by rfl

@[simp] theorem cycleTrace_one {d N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    cycleTrace (1 : Equiv.Perm (Fin d)) A = (A.trace) ^ d := by
  rw [cycleTrace_def, Matrix.trace]
  simp only [Equiv.Perm.one_apply, Matrix.diag_apply, Finset.sum_pow', Fintype.piFinset_univ]

/-- On a diagonal matrix `Matrix.diagonal x`, `cycleTrace σ` evaluates the symmetric power-sum
`MvPolynomial.psumPart (Fin N) ℂ σ.partition` at `x`. -/
theorem cycleTrace_diagonal {d N : ℕ} (σ : Equiv.Perm (Fin d)) (x : Fin N → ℂ) :
    cycleTrace σ (Matrix.diagonal x) =
      MvPolynomial.eval x (MvPolynomial.psumPart (Fin N) ℂ σ.partition) := by
  classical
  rw [cycleTrace_def, TauCeti.psumPart_partition_eq_sum_prod_X, map_sum]
  have hzero : ∀ i : Fin d → Fin N, ¬ i ∘ σ = i →
      ∏ r : Fin d, Matrix.diagonal x (i r) (i (σ r)) = 0 := fun i hi ↦ by
    have hne : ∃ r : Fin d, i (σ r) ≠ i r := by
      by_contra hall
      push Not at hall
      exact hi (funext hall)
    obtain ⟨r, hr⟩ := hne
    refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
    rw [Matrix.diagonal_apply_ne _ hr.symm]
  rw [← Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin d → Fin N)))
    (fun i : Fin d → Fin N ↦ i ∘ σ = i)
    fun i ↦ ∏ r : Fin d, Matrix.diagonal x (i r) (i (σ r))]
  have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin d → Fin N ↦ ¬ i ∘ σ = i),
      ∏ r : Fin d, Matrix.diagonal x (i r) (i (σ r)) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ hzero i (Finset.mem_filter.mp hi).2
  rw [h2, add_zero]
  refine Finset.sum_bij (fun i _ ↦ i)
    (fun i hi ↦ by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hi)
    (fun _ _ _ _ h ↦ h)
    (fun i hi ↦ ⟨i, by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hi, rfl⟩)
    fun i hi ↦ ?_
  have hiP : ∀ r : Fin d, i (σ r) = i r := fun r ↦ congrFun (Finset.mem_filter.mp hi).2 r
  rw [map_prod]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [hiP r, Matrix.diagonal_apply_eq, MvPolynomial.eval_X]

/-- `cycleTrace σ` is invariant under unitary conjugation `U * A * star U`. -/
@[simp] theorem cycleTrace_conj_unitary {d N : ℕ} (σ : Equiv.Perm (Fin d))
    (U : Matrix.unitaryGroup (Fin N) ℂ) (A : Matrix (Fin N) (Fin N) ℂ) :
    cycleTrace σ ((U : Matrix (Fin N) (Fin N) ℂ) * A * star (U : Matrix (Fin N) (Fin N) ℂ)) =
      cycleTrace σ A := by
  have hUstar : (U : Matrix (Fin N) (Fin N) ℂ)ᴴ * (U : Matrix (Fin N) (Fin N) ℂ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
  have hdelta : ∀ k l : Fin N,
      (∑ i : Fin N, (U : Matrix (Fin N) (Fin N) ℂ)ᴴ k i * (U : Matrix (Fin N) (Fin N) ℂ) i l) =
        if k = l then 1 else 0 := fun k l ↦ by
    have h := congrFun (congrFun hUstar k) l
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  rw [cycleTrace_def, cycleTrace_def]
  have hexp : ∀ i : Fin d → Fin N,
      (∏ r : Fin d, ((U : Matrix (Fin N) (Fin N) ℂ) * A *
          star (U : Matrix (Fin N) (Fin N) ℂ)) (i r) (i (σ r))) =
        ∑ j : Fin d → Fin N, ∑ k : Fin d → Fin N,
          ∏ r : Fin d, ((U : Matrix (Fin N) (Fin N) ℂ) (i r) (j r) *
            A (j r) (k r) * (U : Matrix (Fin N) (Fin N) ℂ)ᴴ (k r) (i (σ r))) := fun i ↦ by
    have hent : ∀ r : Fin d,
        ((U : Matrix (Fin N) (Fin N) ℂ) * A * star (U : Matrix (Fin N) (Fin N) ℂ))
          (i r) (i (σ r)) =
        ∑ j : Fin N, ∑ k : Fin N,
          ((U : Matrix (Fin N) (Fin N) ℂ) (i r) j * A j k *
            (U : Matrix (Fin N) (Fin N) ℂ)ᴴ k (i (σ r))) := fun r ↦ by
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.star_eq_conjTranspose, mul_assoc]
    simp_rw [hent, Fintype.prod_sum]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hswap1 :
      (∑ j : Fin d → Fin N, ∑ i : Fin d → Fin N, ∑ k : Fin d → Fin N,
        ∏ r : Fin d, ((U : Matrix (Fin N) (Fin N) ℂ) (i r) (j r) * A (j r) (k r) *
          (U : Matrix (Fin N) (Fin N) ℂ)ᴴ (k r) (i (σ r)))) =
      ∑ j : Fin d → Fin N, ∑ k : Fin d → Fin N, ∑ i : Fin d → Fin N,
        ∏ r : Fin d, ((U : Matrix (Fin N) (Fin N) ℂ) (i r) (j r) * A (j r) (k r) *
          (U : Matrix (Fin N) (Fin N) ℂ)ᴴ (k r) (i (σ r))) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hswap1]
  have hinner : ∀ j k : Fin d → Fin N,
      (∑ i : Fin d → Fin N, ∏ r : Fin d, ((U : Matrix (Fin N) (Fin N) ℂ) (i r) (j r) *
          A (j r) (k r) * (U : Matrix (Fin N) (Fin N) ℂ)ᴴ (k r) (i (σ r)))) =
        (∏ r : Fin d, A (j r) (k r)) *
          ∏ r : Fin d, if k r = j (σ r) then (1 : ℂ) else 0 := fun j k ↦ by
    have hprod : ∀ i : Fin d → Fin N,
        (∏ r : Fin d, ((U : Matrix (Fin N) (Fin N) ℂ) (i r) (j r) * A (j r) (k r) *
            (U : Matrix (Fin N) (Fin N) ℂ)ᴴ (k r) (i (σ r)))) =
          (∏ r : Fin d, A (j r) (k r)) *
            ∏ r : Fin d, ((U : Matrix (Fin N) (Fin N) ℂ)ᴴ (k r) (i (σ r)) *
              (U : Matrix (Fin N) (Fin N) ℂ) (i (σ r)) (j (σ r))) := fun i ↦ by
      have hreidx : (∏ r : Fin d, (U : Matrix (Fin N) (Fin N) ℂ) (i (σ r)) (j (σ r))) =
          ∏ r : Fin d, (U : Matrix (Fin N) (Fin N) ℂ) (i r) (j r) :=
        Fintype.prod_equiv σ _ _ fun _ ↦ rfl
      calc (∏ r : Fin d, ((U : Matrix (Fin N) (Fin N) ℂ) (i r) (j r) * A (j r) (k r) *
            (U : Matrix (Fin N) (Fin N) ℂ)ᴴ (k r) (i (σ r))))
          = (∏ r : Fin d, (U : Matrix (Fin N) (Fin N) ℂ) (i r) (j r)) *
              (∏ r : Fin d, A (j r) (k r)) *
              (∏ r : Fin d, (U : Matrix (Fin N) (Fin N) ℂ)ᴴ (k r) (i (σ r))) := by
            simp only [Finset.prod_mul_distrib]
        _ = (∏ r : Fin d, A (j r) (k r)) *
              ((∏ r : Fin d, (U : Matrix (Fin N) (Fin N) ℂ)ᴴ (k r) (i (σ r))) *
                (∏ r : Fin d, (U : Matrix (Fin N) (Fin N) ℂ) (i (σ r)) (j (σ r)))) := by
            rw [hreidx]; ring
        _ = (∏ r : Fin d, A (j r) (k r)) *
              ∏ r : Fin d, ((U : Matrix (Fin N) (Fin N) ℂ)ᴴ (k r) (i (σ r)) *
                (U : Matrix (Fin N) (Fin N) ℂ) (i (σ r)) (j (σ r))) := by
            simp only [← Finset.prod_mul_distrib]
    simp_rw [hprod, ← Finset.mul_sum]
    congr 1
    have hreidx_sum : (∑ i : Fin d → Fin N, ∏ r : Fin d,
          ((U : Matrix (Fin N) (Fin N) ℂ)ᴴ (k r) (i (σ r)) *
            (U : Matrix (Fin N) (Fin N) ℂ) (i (σ r)) (j (σ r)))) =
        ∑ i : Fin d → Fin N, ∏ r : Fin d,
          ((U : Matrix (Fin N) (Fin N) ℂ)ᴴ (k r) (i r) *
            (U : Matrix (Fin N) (Fin N) ℂ) (i r) (j (σ r))) := by
      refine Fintype.sum_equiv (Equiv.piCongrLeft' (fun _ ↦ Fin N) σ⁻¹) _ _ fun i ↦ ?_
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      have h1 : (Equiv.piCongrLeft' (fun _ : Fin d ↦ Fin N) σ⁻¹) i r = i (σ r) := by
        simp [Equiv.piCongrLeft'_apply, Equiv.Perm.inv_def]
      rw [h1]
    rw [hreidx_sum, ← Fintype.prod_sum
      (fun r j_val ↦ (U : Matrix (Fin N) (Fin N) ℂ)ᴴ (k r) j_val *
        (U : Matrix (Fin N) (Fin N) ℂ) j_val (j (σ r)))]
    refine Finset.prod_congr rfl fun r _ ↦ hdelta (k r) (j (σ r))
  simp_rw [hinner]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hk_val : ∀ k : Fin d → Fin N,
      (∏ r : Fin d, A (j r) (k r)) * (∏ r : Fin d, if k r = j (σ r) then (1 : ℂ) else 0) =
        if k = fun r ↦ j (σ r) then ∏ r : Fin d, A (j r) (j (σ r)) else 0 := fun k ↦ by
    by_cases hk : k = fun r ↦ j (σ r)
    · subst hk; simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]
      have hne : ∃ r : Fin d, k r ≠ j (σ r) := by
        by_contra hall
        push Not at hall
        exact hk (funext hall)
      obtain ⟨r, hr⟩ := hne
      have hp0 : (∏ s : Fin d, if k s = j (σ s) then (1 : ℂ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])
      rw [hp0, mul_zero]
  simp_rw [hk_val, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]

private lemma mvPolynomial_eq_of_unitary_diagonal {N : ℕ}
    (Q₁ Q₂ : MvPolynomial (Fin N × Fin N) ℂ)
    (h : ∀ (U : Matrix.unitaryGroup (Fin N) ℂ) (d : Fin N → ℂ),
      MvPolynomial.eval (fun ij ↦
        ((U : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal d *
          star (U : Matrix (Fin N) (Fin N) ℂ)) ij.1 ij.2) Q₁ =
      MvPolynomial.eval (fun ij ↦
        ((U : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal d *
          star (U : Matrix (Fin N) (Fin N) ℂ)) ij.1 ij.2) Q₂) :
    Q₁ = Q₂ := by
  refine MvPolynomial.eq_of_eval_eq_on_unitaryGroup fun U hU ↦ ?_
  have hnorm : IsStarNormal U :=
    ⟨by rw [Commute, SemiconjBy, mem_unitaryGroup_iff.mp hU, mem_unitaryGroup_iff'.mp hU]⟩
  obtain ⟨V, hV, d, hd⟩ := Matrix.exists_mem_unitaryGroup_star_mul_mul_eq_diagonal U
  let V' : Matrix.unitaryGroup (Fin N) ℂ := ⟨V, hV⟩
  have hUeq : U = (V' : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal d *
      star (V' : Matrix (Fin N) (Fin N) ℂ) := by
    calc
      U = ((V' : Matrix (Fin N) (Fin N) ℂ) * star (V' : Matrix (Fin N) (Fin N) ℂ)) * U *
            ((V' : Matrix (Fin N) (Fin N) ℂ) * star (V' : Matrix (Fin N) (Fin N) ℂ)) := by
        rw [← Unitary.coe_star, Unitary.coe_mul_star_self, Matrix.one_mul, Matrix.mul_one]
      _ = (V' : Matrix (Fin N) (Fin N) ℂ) * (star V * U * V) *
            star (V' : Matrix (Fin N) (Fin N) ℂ) := by
        simp only [V', Matrix.mul_assoc]
      _ = (V' : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal d *
            star (V' : Matrix (Fin N) (Fin N) ℂ) := by
        rw [hd]
  rw [hUeq]
  exact h V' d

/-- `cycleTrace σ A` equals `Matrix.symmetricEval` applied to `psumPart (Fin N) ℂ σ.partition`. -/
theorem cycleTrace_eq_symmetricEval {d N : ℕ} (σ : Equiv.Perm (Fin d))
    (A : Matrix (Fin N) (Fin N) ℂ) :
    cycleTrace σ A =
      Matrix.symmetricEval N
        ⟨MvPolynomial.psumPart (Fin N) ℂ σ.partition,
          TauCeti.psumPart_isSymmetric ℂ σ.partition⟩ A := by
  let Q₁ : MvPolynomial (Fin N × Fin N) ℂ :=
    ∑ i : Fin d → Fin N, ∏ r : Fin d, MvPolynomial.X (i r, i (σ r))
  have hQ₁ : ∀ M : Matrix (Fin N) (Fin N) ℂ,
      cycleTrace σ M = MvPolynomial.eval (fun ij ↦ M ij.1 ij.2) Q₁ := fun M ↦ by
    simp [Q₁, cycleTrace_def, map_sum, map_prod]
  let Q₀ := (MvPolynomial.esymmAlgEquiv (Fin N) ℂ rfl).symm
    ⟨MvPolynomial.psumPart (Fin N) ℂ σ.partition,
      TauCeti.psumPart_isSymmetric ℂ σ.partition⟩
  let Xmat := Matrix.mvPolynomialX (Fin N) (Fin N) ℂ
  let f : Fin (Fintype.card (Fin N)) → MvPolynomial (Fin N × Fin N) ℂ := fun i ↦
    MvPolynomial.C ((-1 : ℂ) ^ ((i : ℕ) + 1)) * Xmat.charpoly.coeff (N - ((i : ℕ) + 1))
  let Q₂ : MvPolynomial (Fin N × Fin N) ℂ := MvPolynomial.eval₂ MvPolynomial.C f Q₀
  have hQ₂ : ∀ M : Matrix (Fin N) (Fin N) ℂ,
      Matrix.symmetricEval N
        ⟨MvPolynomial.psumPart (Fin N) ℂ σ.partition,
          TauCeti.psumPart_isSymmetric ℂ σ.partition⟩ M =
        MvPolynomial.eval (fun ij ↦ M ij.1 ij.2) Q₂ := fun M ↦ by
    let evM : MvPolynomial (Fin N × Fin N) ℂ →+* ℂ :=
      MvPolynomial.eval fun ij : Fin N × Fin N ↦ M ij.1 ij.2
    have hcp : M.charpoly = Xmat.charpoly.map evM := by
      have hM : Xmat.map evM = M := by ext i j; simp [Xmat, evM]
      rw [← hM, Matrix.charpoly_map]
    have hesymm : ∀ i : Fin (Fintype.card (Fin N)),
        evM (f i) = M.charpoly.roots.esymm ((i : ℕ) + 1) := fun i ↦ by
      have hroots : Multiset.card M.charpoly.roots = M.charpoly.natDegree :=
        (IsAlgClosed.splits M.charpoly).natDegree_eq_card_roots.symm
      have hdeg : M.charpoly.natDegree = N :=
        (Matrix.charpoly_natDegree_eq_dim M).trans (Fintype.card_fin N)
      have hi : (i : ℕ) < N := by simpa using i.isLt
      have hle : N - ((i : ℕ) + 1) ≤ M.charpoly.natDegree := by omega
      have hvieta := Polynomial.coeff_eq_esymm_roots_of_card hroots hle
      have hsub : M.charpoly.natDegree - (N - ((i : ℕ) + 1)) = (i : ℕ) + 1 := by omega
      rw [hsub, M.charpoly_monic.leadingCoeff, one_mul] at hvieta
      simp only [f, map_mul]
      rw [MvPolynomial.eval_C, ← Polynomial.coeff_map, ← hcp, hvieta, ← mul_assoc, ← mul_pow,
        neg_one_mul, neg_neg, one_pow, one_mul]
    have hcomp : evM.comp (MvPolynomial.C : ℂ →+* MvPolynomial (Fin N × Fin N) ℂ) =
        RingHom.id ℂ := by
      ext x; simp [evM]
    have heval := MvPolynomial.hom_eval₂ Q₀
      (MvPolynomial.C : ℂ →+* MvPolynomial (Fin N × Fin N) ℂ) evM f
    rw [hcomp, funext hesymm] at heval
    rw [Matrix.symmetricEval_def, MvPolynomial.symmetricSubalgebra.aevalMultiset_apply,
      MvPolynomial.aeval_def]
    exact heval.symm
  have hQeq : Q₁ = Q₂ := mvPolynomial_eq_of_unitary_diagonal Q₁ Q₂ fun V' d' ↦ by
    let U : Matrix (Fin N) (Fin N) ℂ :=
      (V' : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal d' * star (V' : Matrix (Fin N) (Fin N) ℂ)
    rw [← hQ₁ U, ← hQ₂ U]
    dsimp only [U]
    rw [cycleTrace_conj_unitary, cycleTrace_diagonal, Matrix.symmetricEval_unitary_conj,
      Matrix.symmetricEval_diagonal]
  rw [hQ₁ A, hQeq, ← hQ₂ A]

private lemma schurPoly_fin_eq_diagramSchurPoly_mm (N d : ℕ) (mu : d.Partition) :
    TauCeti.schurPoly (Fin N) ℂ mu =
      TauCeti.diagramSchurPoly N ℂ (YoungDiagram.ofPartition mu) := by
  rw [TauCeti.schurPoly_eq_rename, TauCeti.rename_diagramSchurPoly]

/-- **Frobenius's expansion of cycle-trace power sums in Schur polynomials**:
`cycleTrace σ A = ∑ λ ⊢ d, χ^λ(σ) · s_λ(A)`. -/
theorem cycleTrace_eq_sum_schurPoly {d N : ℕ} (σ : Equiv.Perm (Fin d))
    (A : Matrix (Fin N) (Fin N) ℂ) :
    cycleTrace σ A =
      ∑ lam : d.Partition,
        (TauCeti.spechtChar lam σ : ℂ) *
          Matrix.schurPoly N (YoungDiagram.ofPartition lam) A := by
  rw [cycleTrace_eq_symmetricEval]
  let ρ : d.Partition := (TauCeti.partitionEquivConjClasses d).symm (ConjClasses.mk σ)
  have hsym : (⟨MvPolynomial.psumPart (Fin N) ℂ σ.partition,
        TauCeti.psumPart_isSymmetric ℂ σ.partition⟩ :
        MvPolynomial.symmetricSubalgebra (Fin N) ℂ) =
      ∑ lam : d.Partition, TauCeti.spechtChar lam σ •
        ⟨TauCeti.diagramSchurPoly N ℂ (YoungDiagram.ofPartition lam),
          TauCeti.isSymmetric_diagramSchurPoly N ℂ (YoungDiagram.ofPartition lam)⟩ := by
    ext1
    push_cast
    have hpsum : MvPolynomial.psumPart (Fin N) ℂ σ.partition =
        MvPolynomial.psumPart (Fin N) ℂ ρ := by
      simp only [MvPolynomial.psumPart, TauCeti.parts_partitionEquivConjClasses_symm_mk d σ, ρ]
    rw [hpsum, TauCeti.psumPart_eq_sum_spechtCharValue_smul_schurPoly (σ := Fin N) ℂ ρ]
    refine Finset.sum_congr rfl fun lam _ ↦ ?_
    rw [TauCeti.spechtChar_eq_value lam σ, schurPoly_fin_eq_diagramSchurPoly_mm]
  rw [hsym, Matrix.symmetricEval_sum]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  rw [Matrix.symmetricEval_zsmul, ← Matrix.schurPoly_def]

/-- **Dual Frobenius formula**: `d! · s_λ(A) = ∑_{σ ∈ S_d} χ^λ(σ) · cycleTrace σ A`. -/
theorem factorial_mul_schurPoly_eq_sum_cycleTrace {d N : ℕ} (lam : d.Partition)
    (A : Matrix (Fin N) (Fin N) ℂ) :
    ((d ! : ℕ) : ℂ) * Matrix.schurPoly N (YoungDiagram.ofPartition lam) A =
      ∑ σ : Equiv.Perm (Fin d), (TauCeti.spechtChar lam σ : ℂ) * cycleTrace σ A := by
  simp_rw [cycleTrace_eq_sum_schurPoly, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ mu : d.Partition,
      (∑ σ : Equiv.Perm (Fin d), (TauCeti.spechtChar lam σ : ℂ) *
        ((TauCeti.spechtChar mu σ : ℂ) *
          Matrix.schurPoly N (YoungDiagram.ofPartition mu) A)) =
      if mu = lam then
        ((d ! : ℕ) : ℂ) * Matrix.schurPoly N (YoungDiagram.ofPartition lam) A
      else 0 := fun mu ↦ by
    have hpull : (∑ σ : Equiv.Perm (Fin d), (TauCeti.spechtChar lam σ : ℂ) *
          ((TauCeti.spechtChar mu σ : ℂ) *
            Matrix.schurPoly N (YoungDiagram.ofPartition mu) A)) =
        (∑ σ : Equiv.Perm (Fin d),
          (TauCeti.spechtChar lam σ : ℂ) * (TauCeti.spechtChar mu σ : ℂ)) *
          Matrix.schurPoly N (YoungDiagram.ofPartition mu) A := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ _ ↦ by ring
    rw [hpull]
    have horth := FDRep.char_orthonormal (TauCeti.spechtModuleℂ lam) (TauCeti.spechtModuleℂ mu)
    have hinv : ∀ σ : Equiv.Perm (Fin d),
        (TauCeti.spechtModuleℂ mu).character σ⁻¹ = (TauCeti.spechtChar mu σ : ℂ) := fun σ ↦ by
      rw [TauCeti.character_spechtModuleℂ_intCast, ← TauCeti.spechtChar_eq_of_partition_eq mu
        (Equiv.Perm.partition_eq_of_isConj.mp
          (Equiv.Perm.isConj_iff_cycleType_eq.mpr (Equiv.Perm.cycleType_inv σ)))]
    have hlam : ∀ σ : Equiv.Perm (Fin d),
        (TauCeti.spechtModuleℂ lam).character σ = (TauCeti.spechtChar lam σ : ℂ) :=
      fun σ ↦ TauCeti.character_spechtModuleℂ_intCast lam σ
    simp_rw [hlam, hinv] at horth
    rw [Nat.card_perm, Nat.card_fin] at horth
    have hfac : ((d ! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos d).ne'
    have hsum_eq : (∑ σ : Equiv.Perm (Fin d),
          (TauCeti.spechtChar lam σ : ℂ) * (TauCeti.spechtChar mu σ : ℂ)) =
        if mu = lam then ((d ! : ℕ) : ℂ) else 0 := by
      have hmul := congrArg (((d ! : ℕ) : ℂ) * ·) horth
      rw [← mul_assoc, mul_inv_cancel₀ hfac, one_mul] at hmul
      rw [hmul]
      classical
      by_cases hml : mu = lam
      · subst hml
        have hne : Nonempty (TauCeti.spechtModuleℂ mu ≅ TauCeti.spechtModuleℂ mu) :=
          ⟨CategoryTheory.Iso.refl _⟩
        simp [hne]
      · have hne : ¬ Nonempty (TauCeti.spechtModuleℂ lam ≅ TauCeti.spechtModuleℂ mu) := by
          rw [TauCeti.spechtModuleℂ_iso_iff]; exact Ne.symm hml
        simp [hml, hne]
    rw [hsum_eq]
    by_cases hml : mu = lam
    · subst hml; simp
    · simp [hml]
  rw [Finset.sum_congr rfl fun mu _ ↦ hterm mu, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]

/-- Product-of-cycles expression for `cycleTrace`, separating nontrivial cycles and fixed points:
`cycleTrace σ A = (∏ c ∈ σ.cycleFactorsFinset, (A ^ c.support.card).trace) * A.trace ^ _` -/
theorem cycleTrace_eq_prod_cycleFactorsFinset {d N : ℕ} (σ : Equiv.Perm (Fin d))
    (A : Matrix (Fin N) (Fin N) ℂ) :
    cycleTrace σ A =
      (∏ c ∈ σ.cycleFactorsFinset, (A ^ c.support.card).trace) *
        A.trace ^ (d - σ.support.card) := by
  classical
  rw [cycleTrace_eq_symmetricEval]
  let Q₁ : MvPolynomial (Fin N × Fin N) ℂ :=
    ∑ i : Fin d → Fin N, ∏ r : Fin d, MvPolynomial.X (i r, i (σ r))
  have hQ₁ : ∀ M : Matrix (Fin N) (Fin N) ℂ,
      Matrix.symmetricEval N
        ⟨MvPolynomial.psumPart (Fin N) ℂ σ.partition,
          TauCeti.psumPart_isSymmetric ℂ σ.partition⟩ M =
        MvPolynomial.eval (fun ij ↦ M ij.1 ij.2) Q₁ := fun M ↦ by
    rw [← cycleTrace_eq_symmetricEval]
    simp [Q₁, cycleTrace_def, map_sum, map_prod]
  let Q₂ : MvPolynomial (Fin N × Fin N) ℂ :=
    (∏ c ∈ σ.cycleFactorsFinset,
      (Matrix.mvPolynomialX (Fin N) (Fin N) ℂ ^ c.support.card).trace) *
      (Matrix.mvPolynomialX (Fin N) (Fin N) ℂ).trace ^ (d - σ.support.card)
  have hQ₂ : ∀ M : Matrix (Fin N) (Fin N) ℂ,
      (∏ c ∈ σ.cycleFactorsFinset, (M ^ c.support.card).trace) *
        M.trace ^ (d - σ.support.card) =
        MvPolynomial.eval (fun ij ↦ M ij.1 ij.2) Q₂ := fun M ↦ by
    let evM : MvPolynomial (Fin N × Fin N) ℂ →+* ℂ :=
      MvPolynomial.eval fun ij : Fin N × Fin N ↦ M ij.1 ij.2
    have htr : ∀ k : ℕ, (M ^ k).trace =
        evM (Matrix.mvPolynomialX (Fin N) (Fin N) ℂ ^ k).trace := fun k ↦ by
      have hmap : evM.mapMatrix (Matrix.mvPolynomialX (Fin N) (Fin N) ℂ ^ k) = M ^ k := by
        rw [RingHom.mapMatrix_apply, Matrix.map_pow]
        congr 1; ext i j; simp [evM]
      rw [← hmap]
      simp [evM, Matrix.trace, map_sum]
    have htr1 : M.trace = evM (Matrix.mvPolynomialX (Fin N) (Fin N) ℂ).trace := by
      simpa using htr 1
    simp only [Q₂, map_mul, map_pow, map_prod, htr1]
    congr 1
    refine Finset.prod_congr rfl fun c _ ↦ htr c.support.card
  have hQeq : Q₁ = Q₂ := mvPolynomial_eq_of_unitary_diagonal Q₁ Q₂ fun V' d' ↦ by
    let U : Matrix (Fin N) (Fin N) ℂ :=
      (V' : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal d' * star (V' : Matrix (Fin N) (Fin N) ℂ)
    rw [← hQ₁ U, ← hQ₂ U]
    dsimp only [U]
    rw [Matrix.symmetricEval_unitary_conj, Matrix.symmetricEval_diagonal]
    have hconj_pow : ∀ k : ℕ,
        (((V' : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal d' *
            star (V' : Matrix (Fin N) (Fin N) ℂ)) ^ k).trace =
          (Matrix.diagonal d' ^ k).trace := fun k ↦ by
      have hpow : ((V' : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal d' *
            star (V' : Matrix (Fin N) (Fin N) ℂ)) ^ k =
          (V' : Matrix (Fin N) (Fin N) ℂ) * (Matrix.diagonal d') ^ k *
            star (V' : Matrix (Fin N) (Fin N) ℂ) := by
        induction k with
        | zero => simp
        | succ m ih =>
          rw [pow_succ, ih]
          calc ((V' : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal d' ^ m *
                  star (V' : Matrix (Fin N) (Fin N) ℂ)) *
                ((V' : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal d' *
                  star (V' : Matrix (Fin N) (Fin N) ℂ))
              = (V' : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal d' ^ m *
                  (star (V' : Matrix (Fin N) (Fin N) ℂ) * (V' : Matrix (Fin N) (Fin N) ℂ)) *
                  Matrix.diagonal d' * star (V' : Matrix (Fin N) (Fin N) ℂ) := by
                simp only [Matrix.mul_assoc]
            _ = (V' : Matrix (Fin N) (Fin N) ℂ) * (Matrix.diagonal d') ^ (m + 1) *
                  star (V' : Matrix (Fin N) (Fin N) ℂ) := by
                rw [Unitary.coe_star_mul_self, Matrix.mul_one, pow_succ]
                simp only [Matrix.mul_assoc]
      rw [hpow, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Unitary.coe_star_mul_self,
        Matrix.one_mul]
    have hconj1 :
        ((V' : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal d' *
            star (V' : Matrix (Fin N) (Fin N) ℂ)).trace =
          (Matrix.diagonal d').trace := by
      simpa using hconj_pow 1
    simp_rw [hconj_pow, hconj1, Matrix.diagonal_pow, Matrix.trace_diagonal,
      MvPolynomial.psumPart, Equiv.Perm.parts_partition, Multiset.map_add, Multiset.prod_add,
      Equiv.Perm.cycleType_def, Finset.prod_eq_multiset_prod, Multiset.map_map, Function.comp_apply,
      Multiset.map_replicate, Multiset.prod_replicate]
    have h1 : MvPolynomial.eval d' (MvPolynomial.psum (Fin N) ℂ 1) = ∑ i : Fin N, d' i := by
      simp [MvPolynomial.psum]
    rw [map_mul, map_pow, h1]
    have hprod_cyc : MvPolynomial.eval d'
        ((σ.cycleFactorsFinset.1.map fun c ↦ MvPolynomial.psum (Fin N) ℂ c.support.card).prod) =
        ∏ c ∈ σ.cycleFactorsFinset, ∑ i : Fin N, d' i ^ c.support.card := by
      rw [map_multiset_prod, Multiset.map_map]
      simp only [Function.comp_apply]
      rw [← Finset.prod_eq_multiset_prod]
      refine Finset.prod_congr rfl fun c _ ↦ by simp [MvPolynomial.psum]
    rw [hprod_cyc, Fintype.card_fin]
    congr 1
  rw [hQ₁ A, hQeq, ← hQ₂ A]

end CycleTrace

/-! ### 2. GUE cycle-trace Wick contraction formula -/

section GUECycleWick

/-- `cycleTrace σ (gueMat g)` is integrable under `gaussianMatrixMeasure N`. -/
theorem integrable_cycleTrace_gueMat {d N : ℕ} (σ : Equiv.Perm (Fin d)) :
    Integrable (fun g : Fin N × Fin N → ℝ ↦ cycleTrace σ (gueMat g))
      (gaussianMatrixMeasure N) := by
  simp_rw [cycleTrace_def]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    integrable_prod_gueMat i (fun r ↦ i (σ r))

private lemma fpfi_pair_eq_iff {d N : ℕ} (σ : Equiv.Perm (Fin d)) (τ : FPFI d)
    (i : Fin d → Fin N) :
    (∀ r : Fin d, r < τ.1 r → i r = i (σ (τ.1 r)) ∧ i (σ r) = i (τ.1 r)) ↔
      ∀ r : Fin d, i ((σ * τ.1) r) = i r := by
  constructor
  · intro h r
    simp only [Equiv.Perm.mul_apply]
    rcases lt_trichotomy r (τ.1 r) with hlt | heq | hgt
    · exact (h r hlt).1.symm
    · exact (fpfi_ne_self τ r heq.symm).elim
    · have hτ : τ.1 r < τ.1 (τ.1 r) := by
        simpa only [fpfi_apply_apply] using hgt
      have h' := (h (τ.1 r) hτ).2
      simpa only [fpfi_apply_apply] using h'
  · intro h r _
    have h1 := h r
    have h2 := h (τ.1 r)
    simp only [Equiv.Perm.mul_apply, fpfi_apply_apply] at h1 h2
    exact ⟨h1.symm, h2⟩

private lemma card_invariant_colourings {d N : ℕ} (p : Equiv.Perm (Fin d)) :
    (Finset.univ.filter fun i : Fin d → Fin N ↦ ∀ r : Fin d, i (p r) = i r).card =
      N ^ TauCeti.orbitCount p := by
  classical
  have hpow : ∀ (k : ℤ) (i : Fin d → Fin N),
      (∀ r : Fin d, i (p r) = i r) → ∀ a : Fin d, i ((p ^ k) a) = i a := by
    intro k i hi
    induction k using Int.induction_on with
    | zero => intro a; simp
    | succ k ih =>
      intro a
      rw [_root_.zpow_add, _root_.zpow_one, Equiv.Perm.mul_apply]
      exact (ih (p a)).trans (hi a)
    | pred k ih =>
      intro a
      have hinv : ∀ x : Fin d, i (p⁻¹ x) = i x := fun x ↦ by
        have := hi (p⁻¹ x)
        simpa using this.symm
      rw [sub_eq_add_neg, _root_.zpow_add, _root_.zpow_neg_one, Equiv.Perm.mul_apply]
      exact (ih (p⁻¹ a)).trans (hinv a)
  let e : {i : Fin d → Fin N // ∀ r : Fin d, i (p r) = i r} ≃
      (Quotient (Equiv.Perm.SameCycle.setoid p) → Fin N) :=
    { toFun := fun ⟨i, hi⟩ ↦ Quotient.lift i fun a b hab ↦ by
        obtain ⟨k, rfl⟩ := hab
        exact (hpow k i hi a).symm
      invFun := fun f ↦ ⟨fun r ↦ f ⟦r⟧, fun r ↦ by
        refine congrArg f (Quotient.sound ?_)
        exact ⟨-1, by simp⟩⟩
      left_inv := fun ⟨i, hi⟩ ↦ Subtype.ext (funext fun r ↦ rfl)
      right_inv := fun f ↦ funext fun q ↦ by
        induction q using Quotient.ind with
        | _ r => rfl }
  let _ : Fintype (Quotient (Equiv.Perm.SameCycle.setoid p)) := Fintype.ofFinite _
  have hcard := Fintype.card_congr e
  rw [Fintype.card_subtype, Fintype.card_fun, Fintype.card_fin] at hcard
  rw [TauCeti.orbitCount_def, Nat.card_eq_fintype_card]
  exact hcard

/-- **GUE cycle-trace Wick formula**:
`𝔼[cycleTrace σ (gueMat g)] = ∑ τ : FPFI d, N ^ orbitCount (σ * τ)`. -/
theorem integral_cycleTrace_gueMat {d N : ℕ} (σ : Equiv.Perm (Fin d)) :
    ∫ g : Fin N × Fin N → ℝ, cycleTrace σ (gueMat g) ∂(gaussianMatrixMeasure N) =
      ∑ τ : FPFI d, (N : ℂ) ^ TauCeti.orbitCount (σ * τ.1) := by
  simp_rw [cycleTrace_def]
  rw [integral_finsetSum _ fun i _ ↦ integrable_prod_gueMat i (fun r ↦ i (σ r))]
  simp_rw [integral_prod_gueMat]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  have hprod : ∀ i : Fin d → Fin N,
      (∏ r : Fin d, if r < τ.1 r then
          (if i r = i (σ (τ.1 r)) ∧ i (σ r) = i (τ.1 r) then (1 : ℂ) else 0) else 1) =
        if ∀ r : Fin d, i ((σ * τ.1) r) = i r then (1 : ℂ) else 0 := fun i ↦ by
    by_cases hfix : ∀ r : Fin d, i ((σ * τ.1) r) = i r
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hfix h]
      refine Finset.prod_eq_one fun r _ ↦ ?_
      split_ifs with hlt hcond
      · rfl
      · exact (hcond ((fpfi_pair_eq_iff σ τ i).mpr hfix r hlt)).elim
      · rfl
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hfix]
      have hnot : ¬ ∀ r : Fin d, r < τ.1 r → i r = i (σ (τ.1 r)) ∧ i (σ r) = i (τ.1 r) :=
        fun h ↦ hfix ((fpfi_pair_eq_iff σ τ i).mp h)
      push Not at hnot
      obtain ⟨r, hlt, hbad⟩ := hnot
      have hnotand : ¬ (i r = i (σ (τ.1 r)) ∧ i (σ r) = i (τ.1 r)) := fun h ↦ hbad h.1 h.2
      refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hnotand)]
  simp_rw [hprod, Finset.sum_boole, card_invariant_colourings, Nat.cast_pow]

end GUECycleWick

/-! ### 3. Jucys--Murphy orbit-count identity and Gelfand--Tsetlin trace -/

section JucysMurphyOrbit

private lemma list_finRange_succ (d : ℕ) :
    List.finRange (d + 1) = (List.finRange d).map Fin.castSucc ++ [Fin.last d] := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  simp only [List.length_finRange] at hi
  by_cases h : i < d
  · rw [List.getElem_append_left (by simpa using h)]
    simp
  · have hi_eq : i = d := by omega
    subst hi_eq
    rw [List.getElem_append_right (by simp)]
    simp [Fin.last]

private lemma prod_add_jucysMurphy_fin_zero (R : Type*) [CommRing R] (N : ℕ) :
    ((List.finRange 0).map fun k : Fin 0 ↦
        (N : R) • (1 : MonoidAlgebra R (Equiv.Perm (Fin 0))) +
          Equiv.Perm.jucysMurphy R k).prod =
      ∑ σ : Equiv.Perm (Fin 0), (N : R) ^ TauCeti.orbitCount σ • MonoidAlgebra.single σ 1 := by
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 0))) = {1} := by
    ext σ; simp [Subsingleton.elim σ 1]
  rw [List.finRange_zero, List.map_nil, List.prod_nil, huniv, Finset.sum_singleton,
    TauCeti.orbitCount_one, Nat.card_fin, pow_zero, one_smul]
  rfl

private lemma mapDomainAlgHom_finCastSuccHom_single {R : Type*} [CommRing R] (d : ℕ)
    (σ : Equiv.Perm (Fin d)) :
    MonoidAlgebra.mapDomainAlgHom R R (Equiv.Perm.finCastSuccHom d)
        (MonoidAlgebra.single σ (1 : R)) =
      MonoidAlgebra.single (Equiv.Perm.finCastSuccHom d σ) (1 : R) := by
  simp [MonoidAlgebra.mapDomainAlgHom_apply]

private lemma mapDomainAlgHom_finCastSuccHom_jucysMurphy {R : Type*} [CommRing R] {d : ℕ}
    (k : Fin d) :
    MonoidAlgebra.mapDomainAlgHom R R (Equiv.Perm.finCastSuccHom d)
        (Equiv.Perm.jucysMurphy R k) =
      Equiv.Perm.jucysMurphy R k.castSucc := by
  rw [Equiv.Perm.finCastSuccHom_def]
  exact TauCeti.mapDomainAlgHom_finSumPerm_jucysMurphy R k

private lemma semiconj_castSucc_finCastSuccHom {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    Function.Semiconj (Fin.castSucc : Fin d → Fin (d + 1)) σ (Equiv.Perm.finCastSuccHom d σ) :=
  fun i ↦ (Equiv.Perm.finCastSuccHom_apply_castSucc σ i).symm

private lemma orbitCount_finCastSuccHom {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    TauCeti.orbitCount (Equiv.Perm.finCastSuccHom d σ) = TauCeti.orbitCount σ + 1 := by
  have hinj : Function.Injective (Fin.castSucc : Fin d → Fin (d + 1)) := Fin.castSucc_injective d
  have hne : ∀ x : Fin d, x.castSucc ≠ Fin.last d := Fin.castSucc_ne_last
  have hsurj : ∀ y : Fin (d + 1), y ≠ Fin.last d → ∃ x : Fin d, x.castSucc = y := fun y hy ↦
    ⟨⟨y.val, lt_of_le_of_ne (Nat.lt_succ_iff.mp y.isLt) fun h ↦ hy (Fin.ext h)⟩, Fin.ext rfl⟩
  exact (TauCeti.orbitCount_add_one_eq_of_semiconj hinj hne hsurj
    (semiconj_castSucc_finCastSuccHom σ)).symm

private lemma orbitCount_finCastSuccHom_mul_swap {d : ℕ} (σ : Equiv.Perm (Fin d)) (a : Fin d) :
    TauCeti.orbitCount (Equiv.Perm.finCastSuccHom d σ * Equiv.swap a.castSucc (Fin.last d)) =
      TauCeti.orbitCount σ := by
  have hp : Equiv.Perm.finCastSuccHom d σ (Fin.last d) = Fin.last d :=
    Equiv.Perm.finCastSuccHom_apply_last σ
  have h := TauCeti.orbitCount_mul_swap_add_one hp (Fin.castSucc_ne_last a)
  rw [orbitCount_finCastSuccHom] at h
  omega

/-- **Jucys--Murphy generating product equals orbit-count weighted group-algebra sum**:
`((List.finRange d).map fun k ↦ N • 1 + J_k).prod = ∑ σ : S_d, N^{orbitCount σ} • [σ]`. -/
theorem prod_add_jucysMurphy_eq_sum_orbitCount (R : Type*) [CommRing R] (N d : ℕ) :
    ((List.finRange d).map fun k : Fin d ↦
        (N : R) • (1 : MonoidAlgebra R (Equiv.Perm (Fin d))) +
          Equiv.Perm.jucysMurphy R k).prod =
      ∑ σ : Equiv.Perm (Fin d), (N : R) ^ TauCeti.orbitCount σ • MonoidAlgebra.single σ 1 := by
  induction d with
  | zero => exact prod_add_jucysMurphy_fin_zero R N
  | succ d ih =>
    rw [list_finRange_succ, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, List.map_map]
    let ι : MonoidAlgebra R (Equiv.Perm (Fin d)) →ₐ[R]
        MonoidAlgebra R (Equiv.Perm (Fin (d + 1))) :=
      MonoidAlgebra.mapDomainAlgHom R R (Equiv.Perm.finCastSuccHom d)
    have hmap :
        ((List.finRange d).map ((fun k : Fin (d + 1) ↦
            (N : R) • (1 : MonoidAlgebra R (Equiv.Perm (Fin (d + 1)))) +
              Equiv.Perm.jucysMurphy R k) ∘ Fin.castSucc)).prod =
          ι (((List.finRange d).map fun k : Fin d ↦
            (N : R) • (1 : MonoidAlgebra R (Equiv.Perm (Fin d))) +
              Equiv.Perm.jucysMurphy R k).prod) := by
      rw [map_list_prod, List.map_map]
      congr 1
      refine List.map_congr_left fun k _ ↦ ?_
      dsimp only [Function.comp_apply]
      rw [map_add, map_smul, map_one, mapDomainAlgHom_finCastSuccHom_jucysMurphy]
    rw [hmap, ih, map_sum]
    simp_rw [map_smul, ι, mapDomainAlgHom_finCastSuccHom_single]
    have hj : Equiv.Perm.jucysMurphy R (Fin.last d) =
        ∑ a : Fin d, MonoidAlgebra.single (Equiv.swap a.castSucc (Fin.last d)) (1 : R) := by
      rw [Equiv.Perm.jucysMurphy_def]
      symm
      refine Finset.sum_bij (fun a _ ↦ a.castSucc)
        (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.castSucc_lt_last a⟩)
        (fun _ _ _ _ h ↦ Fin.castSucc_injective d h)
        (fun b hb ↦ ⟨⟨b.val, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hj, mul_add, mul_smul_comm, mul_one, Finset.sum_mul]
    simp_rw [Finset.smul_sum, Finset.mul_sum]
    have hsmul_step : ∀ (x : Equiv.Perm (Fin d)) (a : Fin d),
        ((N : R) ^ TauCeti.orbitCount x •
            MonoidAlgebra.single (Equiv.Perm.finCastSuccHom d x) (1 : R)) *
          MonoidAlgebra.single (Equiv.swap a.castSucc (Fin.last d)) (1 : R) =
        (N : R) ^ TauCeti.orbitCount x •
          MonoidAlgebra.single
            (Equiv.Perm.finCastSuccHom d x * Equiv.swap a.castSucc (Fin.last d)) (1 : R) :=
      fun x a ↦ by rw [smul_mul_assoc, MonoidAlgebra.single_mul_single, one_mul]
    have hsplit : (∑ rho : Equiv.Perm (Fin (d + 1)),
          (N : R) ^ TauCeti.orbitCount rho • MonoidAlgebra.single rho (1 : R)) =
        (∑ rho ∈ Finset.univ.filter (fun rho : Equiv.Perm (Fin (d + 1)) ↦
            rho (Fin.last d) = Fin.last d),
          (N : R) ^ TauCeti.orbitCount rho • MonoidAlgebra.single rho (1 : R)) +
        ∑ rho ∈ Finset.univ.filter (fun rho : Equiv.Perm (Fin (d + 1)) ↦
            rho (Fin.last d) ≠ Fin.last d),
          (N : R) ^ TauCeti.orbitCount rho • MonoidAlgebra.single rho (1 : R) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [hsplit]
    congr 1
    · refine Finset.sum_bij (fun σ _ ↦ Equiv.Perm.finCastSuccHom d σ)
        (fun σ _ ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Equiv.Perm.finCastSuccHom_apply_last σ⟩)
        (fun _ _ _ _ h ↦ Equiv.Perm.finCastSuccHom_injective d h)
        (fun rho hrho ↦ ?_)
        (fun σ _ ↦ ?_)
      · obtain ⟨σ, hσ⟩ := MonoidHom.mem_range.mp
          (Equiv.Perm.finLastStabilizer_def d ▸
            Equiv.Perm.mem_finLastStabilizer_iff.mpr (Finset.mem_filter.mp hrho).2)
        exact ⟨σ, Finset.mem_univ _, hσ⟩
      · rw [orbitCount_finCastSuccHom, pow_succ', mul_smul]
    · rw [Finset.sum_comm]
      have hbij : (∑ p : Fin d × Equiv.Perm (Fin d),
            (N : R) ^ TauCeti.orbitCount p.2 •
              MonoidAlgebra.single
                (Equiv.Perm.finCastSuccHom d p.2 * Equiv.swap p.1.castSucc (Fin.last d))
                (1 : R)) =
          ∑ rho ∈ Finset.univ.filter (fun rho : Equiv.Perm (Fin (d + 1)) ↦
              rho (Fin.last d) ≠ Fin.last d),
            (N : R) ^ TauCeti.orbitCount rho • MonoidAlgebra.single rho (1 : R) := by
        refine Finset.sum_bij
          (fun p _ ↦ Equiv.Perm.finCastSuccHom d p.2 * Equiv.swap p.1.castSucc (Fin.last d))
          (fun p _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simp [Equiv.Perm.mul_apply, Equiv.Perm.finCastSuccHom_apply_castSucc,
              Fin.castSucc_ne_last]⟩)
          (fun ⟨a₁, σ₁⟩ _ ⟨a₂, σ₂⟩ _ hEq ↦ ?_)
          (fun rho hrho ↦ ?_)
          (fun ⟨a, σ⟩ _ ↦ by rw [orbitCount_finCastSuccHom_mul_swap])
        · have hinv := congrArg (fun (τ : Equiv.Perm (Fin (d + 1))) ↦ τ⁻¹ (Fin.last d)) hEq
          rw [_root_.mul_inv_rev, _root_.mul_inv_rev, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
            Equiv.swap_inv, Equiv.swap_inv, ← map_inv (Equiv.Perm.finCastSuccHom d),
            ← map_inv (Equiv.Perm.finCastSuccHom d), Equiv.Perm.finCastSuccHom_apply_last,
            Equiv.Perm.finCastSuccHom_apply_last, Equiv.swap_apply_right,
            Equiv.swap_apply_right] at hinv
          have ha : a₁ = a₂ := Fin.castSucc_injective d hinv
          subst ha
          have hσ_cast : Equiv.Perm.finCastSuccHom d σ₁ = Equiv.Perm.finCastSuccHom d σ₂ :=
            mul_right_cancel hEq
          have hσ : σ₁ = σ₂ := Equiv.Perm.finCastSuccHom_injective d hσ_cast
          exact Prod.ext rfl hσ
        · have hne : rho (Fin.last d) ≠ Fin.last d := (Finset.mem_filter.mp hrho).2
          let a : Fin d := ⟨(rho⁻¹ (Fin.last d)).val, by
            have hinv_ne : rho⁻¹ (Fin.last d) ≠ Fin.last d := fun h ↦
              hne (by calc rho (Fin.last d) = rho (rho⁻¹ (Fin.last d)) := by rw [h]
                _ = Fin.last d := by simp)
            have hne_val : (rho⁻¹ (Fin.last d)).val ≠ d := fun hval ↦
              hinv_ne (Fin.ext (hval.trans (Fin.val_last d).symm))
            have := (rho⁻¹ (Fin.last d)).isLt
            omega⟩
          have ha_eq : a.castSucc = rho⁻¹ (Fin.last d) := Fin.ext rfl
          let τ := rho * Equiv.swap a.castSucc (Fin.last d)
          have hτ_last : τ (Fin.last d) = Fin.last d := by
            simp [τ, Equiv.Perm.mul_apply, ha_eq]
          obtain ⟨σ, hσ⟩ := MonoidHom.mem_range.mp
            (Equiv.Perm.finLastStabilizer_def d ▸
              Equiv.Perm.mem_finLastStabilizer_iff.mpr hτ_last)
          refine ⟨(a, σ), Finset.mem_univ _, ?_⟩
          rw [hσ]
          simp [τ, mul_assoc]
      have hrew : (∑ a : Fin d, ∑ x : Equiv.Perm (Fin d),
            ((N : R) ^ TauCeti.orbitCount x •
              MonoidAlgebra.single (Equiv.Perm.finCastSuccHom d x) (1 : R)) *
            MonoidAlgebra.single (Equiv.swap a.castSucc (Fin.last d)) (1 : R)) =
          ∑ p : Fin d × Equiv.Perm (Fin d),
            (N : R) ^ TauCeti.orbitCount p.2 •
              MonoidAlgebra.single
                (Equiv.Perm.finCastSuccHom d p.2 * Equiv.swap p.1.castSucc (Fin.last d))
                (1 : R) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun x _ ↦ hsmul_step x a
      rw [hrew, hbij]

private lemma prod_diagramRisingFactorial_eq {d : ℕ} (N : ℝ) (lam : d.Partition)
    (T : StandardYoungTableau (YoungDiagram.ofPartition lam)) :
    (∏ k : Fin d, (N + (YoungDiagram.cellContent
        (T.toTableau.symm (Fin.cast (YoungDiagram.card_ofPartition lam).symm k)).1 : ℝ))) =
      YoungDiagram.diagramRisingFactorial N (YoungDiagram.ofPartition lam) := by
  rw [YoungDiagram.diagramRisingFactorial_def,
    ← Finset.prod_coe_sort (s := (YoungDiagram.ofPartition lam).cells)
      (f := fun c : ℕ × ℕ ↦ (N + (c.2 : ℝ) - (c.1 : ℝ)))]
  let e : Fin d ≃ (YoungDiagram.ofPartition lam).cells :=
    (Fin.castOrderIso (YoungDiagram.card_ofPartition lam).symm).toEquiv.trans T.toTableau.symm
  refine Fintype.prod_equiv e (fun k ↦ N + (YoungDiagram.cellContent
      (T.toTableau.symm (Fin.cast (YoungDiagram.card_ofPartition lam).symm k)).1 : ℝ))
    (fun c : (YoungDiagram.ofPartition lam).cells ↦
      (N + (c.1.2 : ℝ) - (c.1.1 : ℝ))) fun k ↦ ?_
  simp only [e, Equiv.trans_apply, RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply,
    YoungDiagram.cellContent_def, Int.cast_sub, Int.cast_natCast]
  ring

/-- **Gelfand--Tsetlin trace evaluation of `∑ σ, N^{orbitCount σ} χ^λ(σ)`**:
`∑ σ : S_d, N^{orbitCount σ} * χ^λ(σ) = dim_ℚ(S^λ) * [N]^λ`. -/
theorem sum_orbitCount_mul_spechtChar (N d : ℕ) (lam : d.Partition) :
    ∑ σ : Equiv.Perm (Fin d), (N : ℂ) ^ TauCeti.orbitCount σ * (TauCeti.spechtChar lam σ : ℂ) =
      (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam) : ℂ) *
        YoungDiagram.diagramRisingFactorial (N : ℂ) (YoungDiagram.ofPartition lam) := by
  have hreal :
      ∑ σ : Equiv.Perm (Fin d), (N : ℝ) ^ TauCeti.orbitCount σ * (TauCeti.spechtChar lam σ : ℝ) =
        (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam) : ℝ) *
          YoungDiagram.diagramRisingFactorial (N : ℝ) (YoungDiagram.ofPartition lam) := by
    let ρ := TauCeti.spechtOrthogonalRep lam
    let V := EuclideanSpace ℝ (StandardYoungTableau (YoungDiagram.ofPartition lam))
    let op : V →ₗ[ℝ] V :=
      ρ.asAlgebraHom ((List.finRange d).map fun k : Fin d ↦
        (N : ℝ) • (1 : MonoidAlgebra ℝ (Equiv.Perm (Fin d))) +
          Equiv.Perm.jucysMurphy ℝ k).prod
    have heig : ∀ T : StandardYoungTableau (YoungDiagram.ofPartition lam),
        op (EuclideanSpace.basisFun _ ℝ T) =
          YoungDiagram.diagramRisingFactorial (N : ℝ) (YoungDiagram.ofPartition lam) •
            EuclideanSpace.basisFun _ ℝ T := fun T ↦ by
      let f : Fin d → (V →ₗ[ℝ] V) := fun k ↦
        ρ.asAlgebraHom ((N : ℝ) • (1 : MonoidAlgebra ℝ (Equiv.Perm (Fin d))) +
          Equiv.Perm.jucysMurphy ℝ k)
      let cval : Fin d → ℝ := fun k ↦
        (N : ℝ) + (YoungDiagram.cellContent
          (T.toTableau.symm (Fin.cast (YoungDiagram.card_ofPartition lam).symm k)).1 : ℝ)
      have hfactor : ∀ k : Fin d,
          f k (EuclideanSpace.basisFun _ ℝ T) =
            cval k • EuclideanSpace.basisFun _ ℝ T := fun k ↦ by
        dsimp only [f, cval]
        rw [map_add, map_smul, map_one, LinearMap.add_apply, LinearMap.smul_apply,
          one_apply_eq_self, TauCeti.spechtOrthogonalRep_asAlgebraHom_jucysMurphy_basisFun,
          ← add_smul]
      have hlist_apply : ∀ l : List (Fin d),
          (l.map f).prod (EuclideanSpace.basisFun _ ℝ T) =
            (l.map cval).prod • EuclideanSpace.basisFun _ ℝ T := by
        intro l
        induction l with
        | nil => simp
        | cons a l ih =>
          rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
            mul_apply_eq_comp, ih, map_smul, hfactor a, smul_smul, mul_comm (cval a)]
      have hop_eq : op = ((List.finRange d).map f).prod := by
        dsimp only [op, f]
        rw [map_list_prod, List.map_map]
        rfl
      rw [hop_eq, hlist_apply, ← Fin.prod_univ_def, prod_diagramRisingFactorial_eq]
    have hop_id : op = YoungDiagram.diagramRisingFactorial (N : ℝ) (YoungDiagram.ofPartition lam) •
        LinearMap.id := by
      let b :=
        (EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℝ).toBasis
      refine b.ext fun T ↦ ?_
      simpa only [b, OrthonormalBasis.coe_toBasis, LinearMap.smul_apply, LinearMap.id_apply]
        using heig T
    have htr1 : LinearMap.trace ℝ V op =
        (Module.finrank ℝ V : ℝ) *
          YoungDiagram.diagramRisingFactorial (N : ℝ) (YoungDiagram.ofPartition lam) := by
      rw [hop_id, map_smul, LinearMap.trace_id, smul_eq_mul, mul_comm]
    obtain ⟨eIso⟩ := TauCeti.nonempty_equiv_spechtOrthogonalRep lam
    have hfinV : Module.finrank ℝ V = Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam) := by
      rw [← TauCeti.finrank_spechtModuleℝ lam]
      exact eIso.toLinearEquiv.finrank_eq
    have hchar : ∀ σ : Equiv.Perm (Fin d),
        LinearMap.trace ℝ V (ρ σ) = (TauCeti.spechtChar lam σ : ℝ) := fun σ ↦ by
      have h1 : LinearMap.trace ℝ V (ρ σ) = ρ.character σ := rfl
      have h2 := congrFun (Representation.char_iso eIso) σ
      rw [h1, h2, ← TauCeti.character_spechtModuleℝ_intCast]
      rfl
    have htr2 : LinearMap.trace ℝ V op =
        ∑ σ : Equiv.Perm (Fin d),
          (N : ℝ) ^ TauCeti.orbitCount σ * (TauCeti.spechtChar lam σ : ℝ) := by
      dsimp only [op]
      rw [prod_add_jucysMurphy_eq_sum_orbitCount ℝ N d, map_sum, map_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [map_smul, Representation.asAlgebraHom_single, one_smul, map_smul, smul_eq_mul, hchar]
    rw [← htr2, htr1, hfinV]
  have hc := congrArg Complex.ofRealHom hreal
  simp only [Complex.ofRealHom_eq_coe, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_natCast, Complex.ofReal_intCast] at hc
  have hmap_rf :
      ((YoungDiagram.diagramRisingFactorial (N : ℝ)
        (YoungDiagram.ofPartition lam) : ℝ) : ℂ) =
      YoungDiagram.diagramRisingFactorial (N : ℂ) (YoungDiagram.ofPartition lam) := by
    simpa [Complex.ofRealHom_eq_coe] using
      YoungDiagram.map_diagramRisingFactorial Complex.ofRealHom (N : ℝ)
        (YoungDiagram.ofPartition lam)
  rw [hmap_rf] at hc
  exact hc

end JucysMurphyOrbit

/-! ### 4. FPFI central sum and 1-matrix GUE superintegrability (Eq. (17)) -/

section Superintegrability

private lemma fpfi_partition_parts_eq {m : ℕ} (τ : FPFI (2 * m)) :
    τ.1.partition.parts = (replicatePartition 2 m (by norm_num)).parts := by
  have hsq : τ.1 ^ 2 = 1 := by rw [sq, τ.2.1]
  have hsupp : τ.1.support = Finset.univ := by
    ext r
    simp only [Equiv.Perm.mem_support, Finset.mem_univ, iff_true]
    exact fpfi_ne_self τ r
  have hparts : τ.1.partition.parts = τ.1.cycleType :=
    Equiv.Perm.parts_partition_eq_cycleType_iff.mpr hsupp
  have hcyc : τ.1.cycleType = Multiset.replicate τ.1.cycleType.card 2 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact Equiv.Perm.cycleType_of_pow_prime_eq_one hsq
  have hsum := congrArg Multiset.sum hcyc
  rw [Equiv.Perm.sum_cycleType, hsupp, Finset.card_univ, Fintype.card_fin,
    Multiset.sum_replicate, smul_eq_mul] at hsum
  have hcard : τ.1.cycleType.card = m := by omega
  rw [hparts, hcyc, hcard, replicatePartition_parts]

private lemma mem_replicatePartition_conjClass_iff {m : ℕ} (τ : Equiv.Perm (Fin (2 * m))) :
    τ ∈ (TauCeti.partitionEquivConjClasses (2 * m) (replicatePartition 2 m (by norm_num))).carrier ↔
      τ * τ = 1 ∧ ∀ r : Fin (2 * m), τ r ≠ r := by
  rw [ConjClasses.mem_carrier_iff_mk_eq]
  constructor
  · intro hmk
    have hparts : τ.partition.parts = Multiset.replicate m 2 := by
      have hp := TauCeti.parts_partitionEquivConjClasses_symm_mk (2 * m) τ
      rw [hmk, Equiv.symm_apply_apply, replicatePartition_parts] at hp
      exact hp.symm
    have hord : orderOf τ ∣ 2 := by
      rw [← Equiv.Perm.lcm_parts_partition, hparts]
      refine Multiset.lcm_dvd.mpr fun a ha ↦ ?_
      rw [Multiset.eq_of_mem_replicate ha]
    have hpow2 : τ ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.mp hord
    have hmul : τ * τ = 1 := by simpa [sq] using hpow2
    have hcount1 : τ.partition.parts.count 1 = 0 := by
      rw [hparts, Multiset.count_replicate]
      simp
    have hsupp_card : τ.support.card = 2 * m := by
      rw [Equiv.Perm.count_one_parts_partition, Fintype.card_fin] at hcount1
      have := τ.support.card_le_univ
      rw [Fintype.card_fin] at this
      omega
    have hsupp : τ.support = Finset.univ :=
      Finset.eq_univ_of_card τ.support (by simpa using hsupp_card)
    refine ⟨hmul, fun r ↦ ?_⟩
    exact Equiv.Perm.mem_support.mp (hsupp ▸ Finset.mem_univ r)
  · rintro ⟨hmul, hne⟩
    refine (TauCeti.partitionEquivConjClasses (2 * m)).symm_apply_eq.mp ?_
    apply Nat.Partition.ext
    rw [TauCeti.parts_partitionEquivConjClasses_symm_mk]
    exact fpfi_partition_parts_eq ⟨τ, hmul, hne⟩

/-- Central character sum over fixed-point-free involutions `FPFI d`:
`∑ τ : FPFI d, χ^λ(u * τ) = (d! * s_λ(δ_{k,2}) / dim_ℚ S^λ) * χ^λ(u)`. -/
theorem sum_fpfi_spechtChar {d : ℕ} (lam : d.Partition) (u : Equiv.Perm (Fin d)) :
    ∑ τ : FPFI d, (TauCeti.spechtChar lam (u * τ.1) : ℂ) =
      (((d.factorial : ℂ) * evalDelta ℂ 2 (timeSchur ℂ lam)) /
        (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam) : ℂ)) *
        (TauCeti.spechtChar lam u : ℂ) := by
  by_cases heven : Even d
  · obtain ⟨m, hm⟩ := heven
    have hd : d = 2 * m := by omega
    subst hd
    let ρ₀ : (2 * m).Partition := replicatePartition 2 m (by norm_num)
    let C := TauCeti.partitionEquivConjClasses (2 * m) ρ₀
    let ρ : _root_.Representation ℂ (Equiv.Perm (Fin (2 * m))) (TauCeti.spechtModuleℂ lam) :=
      (TauCeti.spechtModuleℂ lam).ρ
    have : ρ.IsIrreducible := FDRep.isIrreducible_of_simple (TauCeti.spechtModuleℂ lam)
    have hdim_ne : (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (TauCeti.finrank_spechtModule_pos (R := ℚ) lam).ne'
    have hclass : (∑ τ : FPFI (2 * m), (TauCeti.spechtChar lam (u * τ.1) : ℂ)) =
        LinearMap.trace ℂ (TauCeti.spechtModuleℂ lam)
          (ρ u * _root_.Representation.asAlgebraHom ρ (TauCeti.classSum ℂ C)) := by
      rw [TauCeti.Representation.asAlgebraHom_classSum, Finset.mul_sum, map_sum]
      refine Finset.sum_bij (fun τ _ ↦ (⟨τ.1,
          (mem_replicatePartition_conjClass_iff τ.1).mpr τ.2⟩ : C.carrier))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun x : C.carrier ↦ x.1) h))
        (fun x _ ↦ ⟨⟨x.1, (mem_replicatePartition_conjClass_iff x.1).mp x.2⟩,
          Finset.mem_univ _, rfl⟩)
        (fun τ _ ↦ ?_)
      · rw [← map_mul, ← TauCeti.character_spechtModuleℂ_intCast]
        rfl
    have hcent : _root_.Representation.asAlgebraHom ρ (TauCeti.classSum ℂ C) =
        TauCeti.Representation.centralCharacter ρ (TauCeti.classSumCenter C) • LinearMap.id := by
      rw [← TauCeti.classSumCenter_coe (k := ℂ) C, TauCeti.Representation.asAlgebraHom_center]
    rw [hclass, hcent, mul_smul_comm]
    change LinearMap.trace ℂ (TauCeti.spechtModuleℂ lam)
        (TauCeti.Representation.centralCharacter ρ (TauCeti.classSumCenter C) •
          (ρ u * (1 : Module.End ℂ (TauCeti.spechtModuleℂ lam)))) = _
    rw [mul_one, map_smul, smul_eq_mul]
    have htr_u : LinearMap.trace ℂ (TauCeti.spechtModuleℂ lam) (ρ u) =
        (TauCeti.spechtChar lam u : ℂ) := by
      rw [← TauCeti.character_spechtModuleℂ_intCast]; rfl
    rw [htr_u]
    obtain ⟨g₀, hg₀⟩ := C.exists_rep
    have hcc := TauCeti.Representation.centralCharacter_classSumCenter_mul_character_one ρ hg₀
    have hχ1 : ρ.character 1 = (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam) : ℂ) := by
      rw [Representation.char_one, TauCeti.finrank_spechtModuleℂ]
    have hχg : ρ.character g₀ = (TauCeti.spechtCharValue lam ρ₀ : ℂ) := by
      have h1 := TauCeti.character_spechtModuleℂ_intCast lam g₀
      have h2 := TauCeti.spechtCharValue_eq_spechtChar lam ρ₀ hg₀
      rw [← h2] at h1
      exact h1
    have hcard_mul := TauCeti.card_carrier_partitionEquivConjClasses_mul_zPart ρ₀
    have hz : TauCeti.zPart ρ₀ = 2 ^ m * m.factorial := by
      have hsub : ρ₀.parts.toFinset ⊆ {2} := fun x hx ↦ by
        rw [Multiset.mem_toFinset, replicatePartition_parts] at hx
        exact Finset.mem_singleton.mpr (Multiset.eq_of_mem_replicate hx)
      rw [TauCeti.zPart_eq_prod_of_subset ρ₀ hsub, Finset.prod_singleton,
        replicatePartition_parts, Multiset.count_replicate_self]
    have hcardC : (Nat.card C.carrier : ℂ) =
        ((2 * m).factorial : ℂ) * (((2 : ℚ) ^ m * m.factorial : ℚ)⁻¹ : ℂ) := by
      have hmul : (Nat.card C.carrier : ℂ) * (((2 : ℚ) ^ m * m.factorial : ℚ) : ℂ) =
          ((2 * m).factorial : ℂ) := by
        exact_mod_cast (hz ▸ hcard_mul)
      have hz0 : (((2 : ℚ) ^ m * m.factorial : ℚ) : ℂ) ≠ 0 := by positivity
      rw [eq_mul_inv_iff_mul_eq₀ hz0]
      exact hmul
    have hev : evalDelta ℂ 2 (timeSchur ℂ lam) =
        (((2 : ℚ) ^ m * m.factorial : ℚ)⁻¹ : ℂ) * (TauCeti.spechtCharValue lam ρ₀ : ℂ) := by
      rw [evalDelta_timeSchur_eq ℂ (by norm_num : 0 < 2) lam]
      split_ifs with hdiv2
      · have hdiv : 2 * m / 2 = m := Nat.mul_div_cancel_left m (by norm_num)
        have hcast : Equiv.cast (congrArg Nat.Partition (Nat.mul_div_cancel' hdiv2))
            (replicatePartition 2 (2 * m / 2) (by norm_num)) = ρ₀ := by
          apply Nat.Partition.ext
          rw [TauCeti.parts_equivCast (Nat.mul_div_cancel' hdiv2), replicatePartition_parts,
            hdiv, replicatePartition_parts]
        rw [hcast, hdiv, eq_ratCast]
        simp
      · exact absurd ⟨m, rfl⟩ hdiv2
    rw [hχ1, hχg, hcardC] at hcc
    have hcc' : TauCeti.Representation.centralCharacter ρ (TauCeti.classSumCenter C) =
        ((2 * m).factorial : ℂ) * evalDelta ℂ 2 (timeSchur ℂ lam) /
          (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam) : ℂ) := by
      refine eq_div_of_mul_eq hdim_ne ?_
      rw [hcc, hev]
      ring
    rw [hcc']
  · have hodd : Odd d := Nat.not_even_iff_odd.mp heven
    have his : IsEmpty (FPFI d) := isEmpty_fpfi_of_odd hodd
    rw [@Finset.univ_eq_empty (FPFI d) _ his, Finset.sum_empty]
    have heval0 : evalDelta ℂ 2 (timeSchur ℂ lam) = 0 := by
      rw [evalDelta_timeSchur_eq ℂ (by norm_num : 0 < 2) lam]
      split_ifs with hdiv
      · exact absurd (even_iff_two_dvd.mpr hdiv) heven
      · rfl
    simp [heval0]

/-- `Matrix.schurPoly N (ofPartition lam) (gueMat g)` is integrable under
`gaussianMatrixMeasure N`. -/
theorem integrable_schurPoly_gueMat (N d : ℕ) (lam : d.Partition) :
    Integrable
      (fun g : Fin N × Fin N → ℝ ↦
        Matrix.schurPoly N (YoungDiagram.ofPartition lam) (gueMat g))
      (gaussianMatrixMeasure N) := by
  have hfac : ((d ! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos d).ne'
  have heq :
      (fun g : Fin N × Fin N → ℝ ↦
        Matrix.schurPoly N (YoungDiagram.ofPartition lam) (gueMat g)) =
      fun g ↦ (((d ! : ℕ) : ℂ)⁻¹) *
        ∑ σ : Equiv.Perm (Fin d), (TauCeti.spechtChar lam σ : ℂ) * cycleTrace σ (gueMat g) := by
    ext g
    rw [← factorial_mul_schurPoly_eq_sum_cycleTrace lam (gueMat g), inv_mul_cancel_left₀ hfac]
  rw [heq]
  exact (integrable_finsetSum Finset.univ fun σ _ ↦
    (integrable_cycleTrace_gueMat σ).const_mul _).const_mul _

/-- **Eq. (17) of `MM.tex` (1-Matrix GUE Superintegrability)**:
for every `N d : ℕ` and every partition `lam : d.Partition`,
`𝔼[s_λ(Φ)] = ([N]^λ) · s_λ(δ_{k,2})`, where `[N]^λ = s_λ(1) / s_λ(δ_{k,1})`. -/
theorem integral_schurPoly_gueMat (N d : ℕ) (lam : d.Partition) :
    ∫ g : Fin N × Fin N → ℝ,
        Matrix.schurPoly N (YoungDiagram.ofPartition lam) (gueMat g)
        ∂(gaussianMatrixMeasure N) =
      YoungDiagram.diagramRisingFactorial (N : ℂ) (YoungDiagram.ofPartition lam) *
        evalDelta ℂ 2 (timeSchur ℂ lam) := by
  have hfac : ((d ! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos d).ne'
  have hdim_ne : (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (TauCeti.finrank_spechtModule_pos (R := ℚ) lam).ne'
  refine mul_left_cancel₀ hfac ?_
  calc ((d ! : ℕ) : ℂ) * ∫ g : Fin N × Fin N → ℝ,
        Matrix.schurPoly N (YoungDiagram.ofPartition lam) (gueMat g)
        ∂(gaussianMatrixMeasure N)
      = ∫ g : Fin N × Fin N → ℝ,
          ((d ! : ℕ) : ℂ) * Matrix.schurPoly N (YoungDiagram.ofPartition lam) (gueMat g)
          ∂(gaussianMatrixMeasure N) := by
        rw [integral_const_mul]
    _ = ∫ g : Fin N × Fin N → ℝ,
          (∑ σ : Equiv.Perm (Fin d), (TauCeti.spechtChar lam σ : ℂ) * cycleTrace σ (gueMat g))
          ∂(gaussianMatrixMeasure N) := by
        refine integral_congr_ae (ae_of_all _ fun g ↦
          factorial_mul_schurPoly_eq_sum_cycleTrace lam (gueMat g))
    _ = ∑ σ : Equiv.Perm (Fin d), (TauCeti.spechtChar lam σ : ℂ) *
          ∫ g : Fin N × Fin N → ℝ, cycleTrace σ (gueMat g) ∂(gaussianMatrixMeasure N) := by
        rw [integral_finsetSum _ fun σ _ ↦ (integrable_cycleTrace_gueMat σ).const_mul _]
        refine Finset.sum_congr rfl fun σ _ ↦ integral_const_mul _ _
    _ = ∑ σ : Equiv.Perm (Fin d), (TauCeti.spechtChar lam σ : ℂ) *
          ∑ τ : FPFI d, (N : ℂ) ^ TauCeti.orbitCount (σ * τ.1) := by
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [integral_cycleTrace_gueMat]
    _ = ∑ τ : FPFI d, ∑ σ : Equiv.Perm (Fin d),
          (TauCeti.spechtChar lam σ : ℂ) * (N : ℂ) ^ TauCeti.orbitCount (σ * τ.1) := by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm
    _ = ∑ τ : FPFI d, ∑ u : Equiv.Perm (Fin d),
          (TauCeti.spechtChar lam (u * τ.1) : ℂ) * (N : ℂ) ^ TauCeti.orbitCount u := by
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        refine Fintype.sum_equiv (Equiv.mulRight τ.1) _ _ fun σ ↦ ?_
        simp only [Equiv.coe_mulRight, mul_assoc, τ.2.1, mul_one]
    _ = ∑ u : Equiv.Perm (Fin d), (N : ℂ) ^ TauCeti.orbitCount u *
          ∑ τ : FPFI d, (TauCeti.spechtChar lam (u * τ.1) : ℂ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun τ _ ↦ mul_comm _ _
    _ = ∑ u : Equiv.Perm (Fin d), (N : ℂ) ^ TauCeti.orbitCount u *
          ((((d.factorial : ℂ) * evalDelta ℂ 2 (timeSchur ℂ lam)) /
            (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam) : ℂ)) *
            (TauCeti.spechtChar lam u : ℂ)) := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [sum_fpfi_spechtChar]
    _ = (((d.factorial : ℂ) * evalDelta ℂ 2 (timeSchur ℂ lam)) /
          (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam) : ℂ)) *
          ∑ u : Equiv.Perm (Fin d),
            (N : ℂ) ^ TauCeti.orbitCount u * (TauCeti.spechtChar lam u : ℂ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ by ring
    _ = ((d ! : ℕ) : ℂ) *
          (YoungDiagram.diagramRisingFactorial (N : ℂ) (YoungDiagram.ofPartition lam) *
            evalDelta ℂ 2 (timeSchur ℂ lam)) := by
        rw [sum_orbitCount_mul_spechtChar N d lam]
        field_simp [hdim_ne]

/-- **Eq. (17) in ratio form**:
`𝔼[s_λ(Φ)] = (s_λ(1) / s_λ(δ_{k,1})) · s_λ(δ_{k,2})`. -/
theorem integral_schurPoly_gueMat_eq_evalOnes_div (N d : ℕ) (lam : d.Partition) :
    ∫ g : Fin N × Fin N → ℝ,
        Matrix.schurPoly N (YoungDiagram.ofPartition lam) (gueMat g)
        ∂(gaussianMatrixMeasure N) =
      (evalOnes ℂ (N : ℂ) (timeSchur ℂ lam) / evalDelta ℂ 1 (timeSchur ℂ lam)) *
        evalDelta ℂ 2 (timeSchur ℂ lam) := by
  rw [integral_schurPoly_gueMat, evalOnes_div_evalDelta_one]

end Superintegrability

/-! ### 5. Flat Hermitian measure density and generating series `Z_{-2}(t)` -/

section HermitianDensityAndGeneratingSeries

private lemma trace_gueMat_sq_re {N : ℕ} (g : Fin N × Fin N → ℝ) :
    ((gueMat g ^ 2).trace).re = ∑ p : Fin N × Fin N, g p ^ 2 := by
  have hherm := (isHermitian_gueMat g).eq
  calc ((gueMat g ^ 2).trace).re = (((gueMat g * gueMat g).trace).re) := by rw [sq]
    _ = (((gueMat g)ᴴ * gueMat g).trace).re := by
          have h1 : gueMat g * gueMat g = (gueMat g)ᴴ * gueMat g := by rw [hherm]
          rw [h1]
    _ = beyFrobSq (gueMat g) := (frobNormSq_eq_trace_re (gueMat g)).symm
    _ = ∑ p : Fin N × Fin N, g p ^ 2 := frobNormSq_gueMat g

/-- **Flat Hermitian Gaussian density**: `gaussianMatrixMeasure N` equals Lebesgue volume on the
real Hermitian coordinates `Fin N × Fin N → ℝ` weighted by `(2π)^{-N²/2} exp(-1/2 Tr(Φ²))`. -/
theorem gaussianMatrixMeasure_eq_withDensity_trace (N : ℕ) :
    gaussianMatrixMeasure N =
      volume.withDensity fun g : Fin N × Fin N → ℝ ↦
        ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ ^ (N ^ 2) *
          Real.exp (-(1 / 2 : ℝ) * ((gueMat g ^ 2).trace).re)) := by
  rw [gaussianMatrixMeasure_def, pi_gaussianReal_eq_withDensity]
  congr 1
  ext g
  simp_rw [gaussianPDF_def, gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ by positivity)]
  congr 1
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, ← sq, ← Real.exp_sum, trace_gueMat_sq_re, Finset.mul_sum]
  congr 2
  refine Finset.sum_congr rfl fun p _ ↦ by ring

private lemma integral_exp_neg_half_trace_sq (N : ℕ) :
    ∫ g : Fin N × Fin N → ℝ, Real.exp (-(1 / 2 : ℝ) * ((gueMat g ^ 2).trace).re) =
      (Real.sqrt (2 * Real.pi)) ^ (N ^ 2) := by
  have hrew : (fun g : Fin N × Fin N → ℝ ↦
      Real.exp (-(1 / 2 : ℝ) * ((gueMat g ^ 2).trace).re)) =
      fun g ↦ ∏ p : Fin N × Fin N, Real.exp (-(1 / 2 : ℝ) * g p ^ 2) := by
    ext g
    rw [trace_gueMat_sq_re, Finset.mul_sum, ← Real.exp_sum]
  rw [hrew, integral_fintype_prod_volume_eq_pow (fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * x ^ 2))]
  have h1d : ∫ x : ℝ, Real.exp (-(1 / 2 : ℝ) * x ^ 2) = Real.sqrt (2 * Real.pi) := by
    have h := integral_gaussian (1 / 2 : ℝ)
    simpa [neg_mul, div_eq_mul_inv, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ Real.pi),
      mul_comm] using h
  rw [h1d, Fintype.card_prod, Fintype.card_fin, ← sq]

/-- **Normalized flat Hermitian expectation** equals expectation under `gaussianMatrixMeasure N`. -/
theorem integral_mul_exp_neg_half_trace_sq_div (N : ℕ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : Matrix (Fin N) (Fin N) ℂ → E) :
    (∫ g : Fin N × Fin N → ℝ, Real.exp (-(1 / 2 : ℝ) * ((gueMat g ^ 2).trace).re))⁻¹ •
        (∫ g : Fin N × Fin N → ℝ,
          Real.exp (-(1 / 2 : ℝ) * ((gueMat g ^ 2).trace).re) • f (gueMat g)) =
      ∫ g : Fin N × Fin N → ℝ, f (gueMat g) ∂(gaussianMatrixMeasure N) := by
  let c : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ ^ (N ^ 2)
  let ρ : (Fin N × Fin N → ℝ) → ℝ := fun g ↦
    c * Real.exp (-(1 / 2 : ℝ) * ((gueMat g ^ 2).trace).re)
  have hρ_meas : AEMeasurable ρ volume := by
    have hcont : Continuous ρ := by
      refine continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul ?_))
      have hrew : (fun g : Fin N × Fin N → ℝ ↦ ((gueMat g ^ 2).trace).re) =
          fun g ↦ ∑ p : Fin N × Fin N, g p ^ 2 := funext trace_gueMat_sq_re
      rw [hrew]
      exact continuous_finset_sum_mm Finset.univ _ fun p _ ↦ (continuous_apply p).pow 2
    exact hcont.aemeasurable
  have hρ_nn : 0 ≤ᵐ[volume] ρ := ae_of_all _ fun g ↦ by positivity
  rw [gaussianMatrixMeasure_eq_withDensity_trace,
    TauCeti.Probability.integral_withDensity_ofReal hρ_meas hρ_nn]
  simp_rw [ρ, mul_smul, integral_smul]
  rw [integral_exp_neg_half_trace_sq]
  congr 1
  simp [c, inv_pow]

/-- **Flat Hermitian matrix-model form of Eq. (17)** for `Matrix.schurPoly`:
`(∫ exp(-1/2 Tr(Φ²)) s_λ(Φ) dΦ) / (∫ exp(-1/2 Tr(Φ²)) dΦ) = ([N]^λ) · s_λ(δ_{k,2})`. -/
theorem integral_schurPoly_exp_neg_half_trace_sq (N d : ℕ) (lam : d.Partition) :
    ((∫ g : Fin N × Fin N → ℝ,
        (Real.exp (-(1 / 2 : ℝ) * ((gueMat g ^ 2).trace).re) : ℂ) *
          Matrix.schurPoly N (YoungDiagram.ofPartition lam) (gueMat g)) /
      ((∫ g : Fin N × Fin N → ℝ,
          Real.exp (-(1 / 2 : ℝ) * ((gueMat g ^ 2).trace).re) : ℝ) : ℂ)) =
      YoungDiagram.diagramRisingFactorial (N : ℂ) (YoungDiagram.ofPartition lam) *
        evalDelta ℂ 2 (timeSchur ℂ lam) := by
  let c : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ ^ (N ^ 2)
  let ρ : (Fin N × Fin N → ℝ) → ℝ := fun g ↦
    c * Real.exp (-(1 / 2 : ℝ) * ((gueMat g ^ 2).trace).re)
  have hρ_meas : AEMeasurable ρ volume := by
    have hcont : Continuous ρ := by
      refine continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul ?_))
      have hrew : (fun g : Fin N × Fin N → ℝ ↦ ((gueMat g ^ 2).trace).re) =
          fun g ↦ ∑ p : Fin N × Fin N, g p ^ 2 := funext trace_gueMat_sq_re
      rw [hrew]
      exact continuous_finset_sum_mm Finset.univ _ fun p _ ↦ (continuous_apply p).pow 2
    exact hcont.aemeasurable
  have hρ_nn : 0 ≤ᵐ[volume] ρ := ae_of_all _ fun g ↦ by positivity
  have hint_wd :
      ∫ g : Fin N × Fin N → ℝ,
          Matrix.schurPoly N (YoungDiagram.ofPartition lam) (gueMat g)
          ∂(gaussianMatrixMeasure N) =
        ∫ g : Fin N × Fin N → ℝ,
          ρ g • Matrix.schurPoly N (YoungDiagram.ofPartition lam) (gueMat g) := by
    rw [gaussianMatrixMeasure_eq_withDensity_trace]
    exact TauCeti.Probability.integral_withDensity_ofReal hρ_meas hρ_nn _
  rw [← integral_schurPoly_gueMat N d lam, hint_wd, integral_exp_neg_half_trace_sq]
  have hsmul :
      (∫ g : Fin N × Fin N → ℝ,
          ρ g • Matrix.schurPoly N (YoungDiagram.ofPartition lam) (gueMat g)) =
        (c : ℂ) * ∫ g : Fin N × Fin N → ℝ,
          (Real.exp (-(1 / 2 : ℝ) * ((gueMat g ^ 2).trace).re) : ℂ) *
            Matrix.schurPoly N (YoungDiagram.ofPartition lam) (gueMat g) := by
    have hr : (fun g : Fin N × Fin N → ℝ ↦
        ρ g • Matrix.schurPoly N (YoungDiagram.ofPartition lam) (gueMat g)) =
        fun g ↦ (c : ℂ) * ((Real.exp (-(1 / 2 : ℝ) * ((gueMat g ^ 2).trace).re) : ℂ) *
          Matrix.schurPoly N (YoungDiagram.ofPartition lam) (gueMat g)) := by
      ext g
      rw [Complex.real_smul]
      simp only [ρ, Complex.ofReal_mul, mul_assoc]
    rw [hr, integral_const_mul]
  rw [hsmul]
  have hsq : ((Real.sqrt (2 * Real.pi) ^ (N ^ 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  have hc_eq : (c : ℂ) = (((Real.sqrt (2 * Real.pi) ^ (N ^ 2) : ℝ) : ℂ))⁻¹ := by
    simp [c, inv_pow]
  rw [hc_eq, inv_mul_eq_div]

/-- **Generating-series match with `zPartFun ℂ N 2` (Eq. (17) / Eqs. (6)–(7))**:
for every time monomial `α : ℕ+ →₀ ℕ` of weight `d = Finsupp.weight PNat.val α`,
`∑ λ ⊢ d, 𝔼[s_λ(Φ)] * coeff_α(s_λ(t)) = coeff_α(Z_{-2}(t))`. -/
theorem sum_integral_schurPoly_mul_coeff_eq_coeff_zPartFun (N : ℕ) (α : ℕ+ →₀ ℕ) :
    ∑ lam : (Finsupp.weight PNat.val α).Partition,
        (∫ g : Fin N × Fin N → ℝ,
            Matrix.schurPoly N (YoungDiagram.ofPartition lam) (gueMat g)
            ∂(gaussianMatrixMeasure N)) *
          (timeSchur ℂ lam).coeff α =
      MvPowerSeries.coeff α (zPartFun ℂ N 2) := by
  rw [coeff_zPartFun]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  rw [integral_schurPoly_gueMat]

/-- **Trace-correlator match with `zPartFun ℂ N 2`**: for any `d : ℕ` and cycle permutation
`σ : Equiv.Perm (Fin d)`, the GUE expectation of `cycleTrace σ (gueMat g)` equals the exact
time-variable trace expectation computed from the Schur coefficients of `zPartFun ℂ N 2`. -/
theorem integral_cycleTrace_gueMat_eq_sum_coeff_zPartFun {d N : ℕ} (σ : Equiv.Perm (Fin d)) :
    ∫ g : Fin N × Fin N → ℝ, cycleTrace σ (gueMat g) ∂(gaussianMatrixMeasure N) =
      ∑ lam : d.Partition,
        (TauCeti.spechtChar lam σ : ℂ) *
          (YoungDiagram.diagramRisingFactorial (N : ℂ) (YoungDiagram.ofPartition lam) *
            evalDelta ℂ 2 (timeSchur ℂ lam)) := by
  have hint :
      ∫ g : Fin N × Fin N → ℝ, cycleTrace σ (gueMat g) ∂(gaussianMatrixMeasure N) =
        ∫ g : Fin N × Fin N → ℝ,
          ∑ lam : d.Partition,
            (TauCeti.spechtChar lam σ : ℂ) *
              Matrix.schurPoly N (YoungDiagram.ofPartition lam) (gueMat g)
          ∂(gaussianMatrixMeasure N) :=
    integral_congr_ae (ae_of_all _ fun g ↦ cycleTrace_eq_sum_schurPoly σ (gueMat g))
  rw [hint, integral_finsetSum _ fun lam _ ↦ (integrable_schurPoly_gueMat N d lam).const_mul _]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  rw [integral_const_mul, integral_schurPoly_gueMat]

end HermitianDensityAndGeneratingSeries

end Papers.arxiv_2212_10952
