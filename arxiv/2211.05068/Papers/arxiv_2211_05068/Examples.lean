module
/-
Source paper attribution (adapted work):
- Authors: Habibul Islam, Anna-Lena Horlemann
- Title: Galois Hull Dimensions of Gabidulin Codes
- Source: arXiv:2211.05068 (v1), https://arxiv.org/abs/2211.05068
- Copyright: Copyright (c) 2022 Habibul Islam, Anna-Lena Horlemann. Retained under License.
- License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/ ;
  legalcode: https://creativecommons.org/licenses/by/4.0/legalcode)
- Disclaimer of warranties: Provided "as-is" without representations or warranties of any kind
  (see Section 5 of the CC BY 4.0 License).
- Adaptation notice: This Lean 4 module is an AI-generated formalization adapted and modified
  from the mathematical content of the source preprint above.
- Non-endorsement: The original authors and licensors do not endorse this adaptation.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.AdjoinRoot
public import Papers.arxiv_2211_05068.HullDimension

import Mathlib.FieldTheory.Finite.Trace

/-!
# Examples 3.1–3.2, Solution to Problem 3.1, and Concrete Non-Vacuity Witnesses

This module formalizes the worked examples and open-problem resolution in Section 3 of Habibul
Islam and Anna-Lena Horlemann, *"Galois Hull Dimensions of Gabidulin Codes"* (`arXiv:2211.05068v1`,
lines 219–309), together with concrete finite-field instantiations confirming non-vacuity of both
worked examples and both errata counterexamples:

1. **Example 3.1 (`main.tex:219–292`)**:
   * `example3_1_poly`: the primitive irreducible polynomial $X^4 + X + 1 \in \mathbb{F}_2[X]$,
     with irreducibility proved in `irreducible_example3_1_poly`.
   * `example3_1_M`, `example3_1_E`, `example3_1_E_mul_M_mul_transpose_E`, `example3_1_det_E`:
     the $4 \times 4$ trace matrix $M$, change-of-basis matrix $E$, and identities
     $E M E^\top = I_4$ and $\det(E) = 1$.
   * `example3_1_trace_powerBasis`, `example3_1_trace_transformed_basis`,
     `example3_1_selfDualBasis_of_root`: proves from $\omega^4 = \omega + 1$ over $\mathbb{F}_2$
     that the power basis $\{1, \omega, \omega^2, \omega^3\}$ has trace matrix $M$, that
     $\boldsymbol{\alpha} = \{1 + \omega^3, \omega + \omega^3, \omega^2 + \omega^3,
     \omega + \omega^2 + \omega^3\}$ is a self-dual basis of $\mathbb{F}_{2^4}$ over
     $\mathbb{F}_2$, and that $\omega$ is a primitive element of order $15$.
   * `example3_1_verification` and `example3_1_concrete_and_errata_nonvacuous`: verifies all four
     cases $e = 0, 1, 2, 3$ for $G_2(\boldsymbol{\alpha})$ on the concrete field
     `AdjoinRoot example3_1_poly`, and concretely instantiates both errata counterexamples
     (`counterexample_lemma3_2_part2_without_dim_eq_half` and
     `leftGaloisDual_ne_galoisDual_example3_1`).
2. **Solution to Problem 3.1 (`\label{prob}`, `main.tex:296–304`) and Example 3.2
   (`main.tex:307–309`)**:
   * `solution_problem_3_1`: resolves Problem 3.1 via Lemma 2.1, MDS optimality, and Theorem 3.1.
   * `example3_2_thresholds`, `example3_2_gabidulin`, and `example3_2_gabidulin_concrete`
     (instantiated on `GaloisField 3 15`): verifies the threshold values
     $\lfloor \frac{3^e + 15}{3^e + 1} \rfloor \in \{1, 2, 4\}$ and the full family of MDS
     Gabidulin codes over $\mathbb{F}_{3^{15}}$.
-/

public section

namespace Papers.arxiv_2211_05068

open Module Matrix Polynomial RankMetric TauCeti
open scoped Matrix

noncomputable section

/-! ### 1. Example 3.1 ($\mathbb{F}_{2^4} / \mathbb{F}_2$ with $\omega^4 = \omega + 1$) -/

section Example3_1

private lemma zmod2_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact (hx rfl).elim
  · rfl

/-- The defining polynomial $X^4 + X + 1 \in \mathbb{F}_2[X]$ of $\mathbb{F}_{2^4}$ in
Example 3.1 (Section 3, line 220: $\omega^4 = \omega + 1$). -/
def example3_1_poly : (ZMod 2)[X] :=
  X ^ 4 + X + 1

theorem example3_1_poly_def :
    example3_1_poly = (X ^ 4 + X + 1 : (ZMod 2)[X]) := by
  rfl

theorem example3_1_poly_monic : example3_1_poly.Monic := by
  rw [example3_1_poly_def]
  have hdeg : (X + 1 : (ZMod 2)[X]).degree < (X ^ 4 : (ZMod 2)[X]).degree := by
    have h1 : (X + 1 : (ZMod 2)[X]).degree ≤ 1 := by
      refine (Polynomial.degree_add_le _ _).trans (max_le ?_ ?_)
      · simp
      · exact Polynomial.degree_one_le.trans (by decide)
    have h4 : (X ^ 4 : (ZMod 2)[X]).degree = 4 := Polynomial.degree_X_pow 4
    rw [h4]
    exact h1.trans_lt (by decide)
  rw [add_assoc]
  exact (Polynomial.monic_X_pow 4).add_of_left hdeg

theorem example3_1_poly_natDegree : example3_1_poly.natDegree = 4 := by
  rw [example3_1_poly_def, add_assoc]
  have hlt : (X + 1 : (ZMod 2)[X]).natDegree < (X ^ 4 : (ZMod 2)[X]).natDegree := by
    have h1 : (X + 1 : (ZMod 2)[X]).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans (by simp)
    rw [Polynomial.natDegree_X_pow]
    omega
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]

/-- The polynomial $X^4 + X + 1$ is irreducible over $\mathbb{F}_2 = \mathrm{ZMod}\ 2$. -/
theorem irreducible_example3_1_poly : Irreducible example3_1_poly := by
  have hne : example3_1_poly ≠ 0 := example3_1_poly_monic.ne_zero
  have hdeg : example3_1_poly.natDegree = 4 := example3_1_poly_natDegree
  have hnu : ¬ IsUnit example3_1_poly := by
    rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hne, hdeg]
    decide
  refine ⟨hnu, fun a b hab ↦ ?_⟩
  have ha0 : a ≠ 0 := left_ne_zero_of_mul (hab ▸ hne)
  have hb0 : b ≠ 0 := right_ne_zero_of_mul (hab ▸ hne)
  have hsum : a.natDegree + b.natDegree = 4 := by
    rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg]
  have hno_root : ∀ r : ZMod 2, example3_1_poly.eval r ≠ 0 := by
    intro r
    rw [example3_1_poly_def]
    simp only [eval_add, eval_pow, eval_X, eval_one]
    fin_cases r <;> decide
  have hno_deg1 : ∀ p : (ZMod 2)[X], p ∣ example3_1_poly → p.natDegree ≠ 1 := by
    intro p hdvd hdp
    have hp0 : p ≠ 0 := fun h0 ↦ hne (zero_dvd_iff.mp (h0 ▸ hdvd))
    have hmon : p.Monic := zmod2_eq_one_of_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp0)
    set c : ZMod 2 := p.coeff 0
    have hpeq : p = X + C c := by
      ext n
      rcases n with _ | _ | n
      · simp [c]
      · have hlc := hmon.coeff_natDegree
        rw [hdp] at hlc
        simp [hlc]
      · have hgt : p.natDegree < n + 2 := by omega
        simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, Polynomial.coeff_X]
    have hroot : p.eval c = 0 := by
      rw [hpeq]
      simp only [eval_add, eval_X, eval_C]
      clear_value c
      fin_cases c <;> decide
    rcases hdvd with ⟨q, hq⟩
    have h0 : example3_1_poly.eval c = 0 := by
      rw [hq, Polynomial.eval_mul, hroot, zero_mul]
    exact hno_root c h0
  by_cases ha : a.natDegree = 0
  · left
    exact Polynomial.isUnit_iff_degree_eq_zero.mpr
      (by rw [Polynomial.degree_eq_natDegree ha0, ha]; rfl)
  · by_cases hb : b.natDegree = 0
    · right
      exact Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [Polynomial.degree_eq_natDegree hb0, hb]; rfl)
    · exfalso
      have ha1 : a.natDegree ≠ 1 := hno_deg1 a ⟨b, hab⟩
      have hb1 : b.natDegree ≠ 1 := hno_deg1 b ⟨a, by rw [mul_comm, ← hab]⟩
      have ha2 : a.natDegree = 2 := by omega
      have hb2 : b.natDegree = 2 := by omega
      have hquad : ∀ p : (ZMod 2)[X], p ∣ example3_1_poly → p.natDegree = 2 →
          p = X ^ 2 + X + 1 := by
        intro p hdvd hdp
        have hp0 : p ≠ 0 := fun h0 ↦ hne (zero_dvd_iff.mp (h0 ▸ hdvd))
        have hlc : p.coeff 2 = 1 := by
          have h2 := zmod2_eq_one_of_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp0)
          rwa [Polynomial.leadingCoeff, hdp] at h2
        have hpeq : p = X ^ 2 + C (p.coeff 1) * X + C (p.coeff 0) := by
          ext n
          rcases n with _ | _ | _ | n
          · simp
          · simp
          · simp [hlc]
          · have hgt : p.natDegree < n + 3 := by omega
            simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt,
              Polynomial.coeff_X_pow]
        have hno_p_root : ∀ r : ZMod 2, p.eval r ≠ 0 := by
          intro r hr
          rcases hdvd with ⟨q, hq⟩
          exact hno_root r (by rw [hq, Polynomial.eval_mul, hr, zero_mul])
        have hc0 : p.coeff 0 = 1 := by
          have h0 := hno_p_root 0
          rw [hpeq] at h0
          simp only [eval_add, eval_pow, eval_X, eval_mul, eval_C, zero_pow (by decide : 2 ≠ 0),
            mul_zero, add_zero, zero_add] at h0
          exact zmod2_eq_one_of_ne_zero h0
        have hc1 : p.coeff 1 = 1 := by
          have h1 := hno_p_root 1
          rw [hpeq, hc0] at h1
          simp only [eval_add, eval_pow, eval_X, eval_mul, eval_C, one_pow, mul_one,
            map_one, eval_one] at h1
          apply zmod2_eq_one_of_ne_zero
          intro hzero
          rw [hzero, add_zero] at h1
          exact h1 (by decide)
        rw [hpeq, hc0, hc1]
        simp
      have ha_eq : a = X ^ 2 + X + 1 := hquad a ⟨b, hab⟩ ha2
      have hb_eq : b = X ^ 2 + X + 1 := hquad b ⟨a, by rw [mul_comm, ← hab]⟩ hb2
      rw [ha_eq, hb_eq, example3_1_poly_def] at hab
      have hsq : ((X ^ 2 + X + 1) * (X ^ 2 + X + 1) : (ZMod 2)[X]) = X ^ 4 + X ^ 2 + 1 := by
        have h2p : (2 : (ZMod 2)[X]) = 0 := by
          have h2z : (2 : ZMod 2) = 0 := by decide
          rw [← map_ofNat C 2, h2z, map_zero]
        linear_combination (X ^ 3 + X ^ 2 + X) * h2p
      rw [hsq] at hab
      have hcoeff1 := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 1) hab
      simp only [coeff_add, coeff_X_pow, coeff_X, coeff_one] at hcoeff1
      simp at hcoeff1

/-- The $4 \times 4$ trace matrix $M = (\mathrm{Tr}(\beta_i \beta_j))$ of the power basis
$\{1, \omega, \omega^2, \omega^3\}$ of $\mathbb{F}_{2^4}$ over $\mathbb{F}_2$ (where
$\omega^4 = \omega + 1$) in Example 3.1 (Section 3, lines 221–226). -/
def example3_1_M : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  !![0, 0, 0, 1;
     0, 0, 1, 0;
     0, 1, 0, 0;
     1, 0, 0, 1]

/-- The $4 \times 4$ change-of-basis matrix $E$ in Example 3.1 (Section 3, lines 228–233)
transforming $\{1, \omega, \omega^2, \omega^3\}$ into the self-dual basis
$\boldsymbol{\alpha} = \{1 + \omega^3, \omega + \omega^3, \omega^2 + \omega^3,
\omega + \omega^2 + \omega^3\}$. -/
def example3_1_E : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  !![1, 0, 0, 1;
     0, 1, 0, 1;
     0, 0, 1, 1;
     0, 1, 1, 1]

/-- **Example 3.1 matrix identity $E M E^\top = I_4$** (Section 3, line 227). -/
theorem example3_1_E_mul_M_mul_transpose_E :
    example3_1_E * example3_1_M * example3_1_Eᵀ = 1 := by decide

/-- The change-of-basis matrix $E$ of Example 3.1 is invertible over $\mathbb{F}_2$
($\det(E) = 1$). -/
theorem example3_1_det_E : example3_1_E.det = 1 := by decide

/-- **Example 3.1 trace matrix verification** (Section 3, lines 220–226): for any degree-$4$
extension $L$ of $\mathbb{F}_2$ and any $\omega \in L$ satisfying $\omega^4 = \omega + 1$,
the power tuple $\beta = (1, \omega, \omega^2, \omega^3)$ has trace matrix equal to
`example3_1_M`. -/
theorem example3_1_trace_powerBasis {L : Type*} [Field L] [Finite L] [Algebra (ZMod 2) L]
    (hm : Module.finrank (ZMod 2) L = 4) {ω : L} (hω : ω ^ 4 = ω + 1) :
    let β : Fin 4 → L := fun i ↦ ω ^ (i : ℕ)
    ∀ i j : Fin 4, Algebra.trace (ZMod 2) L (β i * β j) = example3_1_M i j := by
  have : FiniteDimensional (ZMod 2) L := Module.Finite.of_finite
  have h2 : (2 : L) = 0 := by
    have h2Z : (2 : ZMod 2) = 0 := by decide
    rw [← map_ofNat (algebraMap (ZMod 2) L) 2, h2Z, map_zero]
  have htr : ∀ x : L, algebraMap (ZMod 2) L (Algebra.trace (ZMod 2) L x) =
      x + x ^ 2 + x ^ 4 + x ^ 8 := fun x ↦ by
    rw [FiniteField.algebraMap_trace_eq_sum_pow, hm, Nat.card_zmod]
    simp [Finset.sum_range_succ]
  have htr_eq : ∀ (x : L) (c : ZMod 2),
      x + x ^ 2 + x ^ 4 + x ^ 8 = algebraMap (ZMod 2) L c →
      Algebra.trace (ZMod 2) L x = c := fun x c hx ↦
    (algebraMap (ZMod 2) L).injective ((htr x).trans hx)
  have hω8 : ω ^ 8 = ω ^ 2 + 1 := by
    linear_combination (ω ^ 4 + ω + 1) * hω + ω * h2
  have hω16 : ω ^ 16 = ω := by
    linear_combination (ω ^ 8 + ω ^ 2 + 1) * hω8 + hω + (ω ^ 2 + 1) * h2
  have htr0 : Algebra.trace (ZMod 2) L 1 = 0 :=
    htr_eq 1 0 (by rw [map_zero]; linear_combination 2 * h2)
  have htr1 : Algebra.trace (ZMod 2) L ω = 0 :=
    htr_eq ω 0 (by rw [map_zero, hω, hω8]; linear_combination (ω + ω ^ 2 + 1) * h2)
  have htr2 : Algebra.trace (ZMod 2) L (ω ^ 2) = 0 :=
    htr_eq (ω ^ 2) 0 (by
      rw [map_zero, show (ω ^ 2) ^ 2 = ω ^ 4 by ring, show (ω ^ 2) ^ 4 = ω ^ 8 by ring,
        show (ω ^ 2) ^ 8 = ω ^ 16 by ring, hω, hω8, hω16]
      linear_combination (ω ^ 2 + ω + 1) * h2)
  have htr3 : Algebra.trace (ZMod 2) L (ω ^ 3) = 1 :=
    htr_eq (ω ^ 3) 1 (by
      have hω6 : ω ^ 6 = ω ^ 3 + ω ^ 2 := by linear_combination ω ^ 2 * hω
      have hω12 : ω ^ 12 = ω ^ 3 + ω ^ 2 + ω + 1 := by
        linear_combination ω ^ 4 * hω8 + (ω ^ 2 + 1) * hω
      have hω24 : ω ^ 24 = ω ^ 3 + ω := by
        linear_combination (ω ^ 12 + ω ^ 3 + ω ^ 2 + ω + 1) * hω12 +
          (ω ^ 2 + 1) * hω + (ω ^ 5 + ω ^ 4 + 2 * ω ^ 3 + 2 * ω ^ 2 + ω + 1) * h2
      rw [show (ω ^ 3) ^ 2 = ω ^ 6 by ring, show (ω ^ 3) ^ 4 = ω ^ 12 by ring,
        show (ω ^ 3) ^ 8 = ω ^ 24 by ring, hω6, hω12, hω24, map_one]
      linear_combination (2 * ω ^ 3 + ω ^ 2 + ω) * h2)
  have htr4 : Algebra.trace (ZMod 2) L (ω ^ 4) = 0 := by
    rw [hω, map_add, htr1, htr0, add_zero]
  have htr5 : Algebra.trace (ZMod 2) L (ω ^ 5) = 0 := by
    rw [show ω ^ 5 = ω * ω ^ 4 by ring, hω, mul_add, mul_one, ← sq, map_add, htr2, htr1, add_zero]
  have htr6 : Algebra.trace (ZMod 2) L (ω ^ 6) = 1 := by
    rw [show ω ^ 6 = ω ^ 2 * ω ^ 4 by ring, hω, mul_add, mul_one,
      show ω ^ 2 * ω = ω ^ 3 by ring, map_add, htr3, htr2, add_zero]
  intro β i j
  change Algebra.trace (ZMod 2) L (ω ^ (i : ℕ) * ω ^ (j : ℕ)) = example3_1_M i j
  rw [← pow_add]
  fin_cases i <;> fin_cases j <;>
    simp [example3_1_M, htr0, htr1, htr2, htr3, htr4, htr5, htr6]

/-- **Example 3.1 change-of-basis trace calculation** (Section 3, line 234): if
$\boldsymbol{\beta} : \mathrm{Fin}\ 4 \to L$ has trace matrix `example3_1_M`, then
$\alpha_i = \sum_{j=1}^4 E_{ij} \beta_j$ has $\mathrm{Tr}(\alpha_i \alpha_k) = \delta_{ik}$. -/
theorem example3_1_trace_transformed_basis {L : Type*} [Field L] [Algebra (ZMod 2) L]
    (β : Fin 4 → L)
    (hM : ∀ i j : Fin 4, Algebra.trace (ZMod 2) L (β i * β j) = example3_1_M i j) :
    let α : Fin 4 → L := fun i ↦ ∑ j : Fin 4, example3_1_E i j • β j
    ∀ i k : Fin 4,
      Algebra.trace (ZMod 2) L (α i * α k) = (1 : Matrix (Fin 4) (Fin 4) (ZMod 2)) i k := by
  intro α i k
  calc Algebra.trace (ZMod 2) L (α i * α k)
      = (example3_1_E * example3_1_M * example3_1_Eᵀ) i k := by
        simp only [α, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, map_sum,
          LinearMap.map_smul, hM, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = (1 : Matrix (Fin 4) (Fin 4) (ZMod 2)) i k := by
        rw [example3_1_E_mul_M_mul_transpose_E]

/-- **Example 3.1 primitivity and self-dual basis construction** (Section 3, lines 220–234):
For any degree-$4$ extension $L$ of $\mathbb{F}_2$ and any $\omega \in L$ with
$\omega^4 = \omega + 1$:
1. $\omega$ is a primitive element of $L$ ($\omega^{15} = 1$ and $\omega^n \ne 1$ for
   $1 \le n < 15$).
2. $\boldsymbol{\alpha} = (1 + \omega^3, \omega + \omega^3, \omega^2 + \omega^3,
   \omega + \omega^2 + \omega^3)$ forms a self-dual $\mathbb{F}_2$-basis of $L$. -/
theorem example3_1_selfDualBasis_of_root {L : Type*} [Field L] [Finite L] [Algebra (ZMod 2) L]
    (hm : Module.finrank (ZMod 2) L = 4) {ω : L} (hω : ω ^ 4 = ω + 1) :
    (ω ^ 15 = 1 ∧ ∀ n : ℕ, 1 ≤ n → n < 15 → ω ^ n ≠ 1) ∧
    ∃ α : Module.Basis (Fin 4) (ZMod 2) L,
      IsSelfDualBasis α ∧
      α 0 = 1 + ω ^ 3 ∧
      α 1 = ω + ω ^ 3 ∧
      α 2 = ω ^ 2 + ω ^ 3 ∧
      α 3 = ω + ω ^ 2 + ω ^ 3 := by
  have : FiniteDimensional (ZMod 2) L := Module.Finite.of_finite
  have h2 : (2 : L) = 0 := by
    have h2Z : (2 : ZMod 2) = 0 := by decide
    rw [← map_ofNat (algebraMap (ZMod 2) L) 2, h2Z, map_zero]
  let β : Fin 4 → L := fun i ↦ ω ^ (i : ℕ)
  have hM : ∀ i j : Fin 4, Algebra.trace (ZMod 2) L (β i * β j) = example3_1_M i j :=
    example3_1_trace_powerBasis hm hω
  let α_vec : Fin 4 → L := fun i ↦ ∑ j : Fin 4, example3_1_E i j • β j
  have htr_α : ∀ i k : Fin 4,
      Algebra.trace (ZMod 2) L (α_vec i * α_vec k) = (1 : Matrix (Fin 4) (Fin 4) (ZMod 2)) i k :=
    example3_1_trace_transformed_basis β hM
  have hα_li : LinearIndependent (ZMod 2) α_vec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 : Algebra.trace (ZMod 2) L ((∑ j : Fin 4, c j • α_vec j) * α_vec i) = 0 := by
      rw [hc, zero_mul, map_zero]
    rw [Finset.sum_mul, map_sum] at h0
    have hsum : ∑ j : Fin 4, Algebra.trace (ZMod 2) L (c j • α_vec j * α_vec i) = c i := by
      simp only [smul_mul_assoc, LinearMap.map_smul, htr_α, Matrix.one_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact hsum.symm.trans h0
  let α : Module.Basis (Fin 4) (ZMod 2) L :=
    basisOfLinearIndependentOfCardEqFinrank hα_li (by rw [Fintype.card_fin, hm])
  have hα_eq : ∀ i : Fin 4, α i = α_vec i := fun i ↦ by
    simp [α]
  have hα0 : α 0 = 1 + ω ^ 3 := by
    rw [hα_eq]; simp [α_vec, β, example3_1_E, Fin.sum_univ_four]
  have hα1 : α 1 = ω + ω ^ 3 := by
    rw [hα_eq]; simp [α_vec, β, example3_1_E, Fin.sum_univ_four]
  have hα2 : α 2 = ω ^ 2 + ω ^ 3 := by
    rw [hα_eq]; simp [α_vec, β, example3_1_E, Fin.sum_univ_four]
  have hα3 : α 3 = ω + ω ^ 2 + ω ^ 3 := by
    rw [hα_eq]; simp [α_vec, β, example3_1_E, Fin.sum_univ_four, add_assoc]
  have hsd : IsSelfDualBasis α := (isSelfDualBasis_iff (α := α)).mpr fun i j ↦ by
    rw [hα_eq, hα_eq, htr_α, Matrix.one_apply]
  have hβ_li : LinearIndependent (ZMod 2) β := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 : ∀ j : Fin 4,
        Algebra.trace (ZMod 2) L ((∑ i : Fin 4, c i • β i) * β j) = 0 := fun j ↦ by
      rw [hc, zero_mul, map_zero]
    have hrow : ∀ j : Fin 4, ∑ i : Fin 4, c i * example3_1_M i j = 0 := fun j ↦ by
      have hj := h0 j
      rw [Finset.sum_mul, map_sum] at hj
      simpa only [smul_mul_assoc, LinearMap.map_smul, hM, smul_eq_mul] using hj
    have hc3 : c 3 = 0 := by simpa [example3_1_M, Fin.sum_univ_four] using hrow 0
    have hc2 : c 2 = 0 := by simpa [example3_1_M, Fin.sum_univ_four] using hrow 1
    have hc1 : c 1 = 0 := by simpa [example3_1_M, Fin.sum_univ_four] using hrow 2
    have hc0 : c 0 = 0 := by simpa [example3_1_M, Fin.sum_univ_four, hc3] using hrow 3
    intro i; fin_cases i <;> assumption
  have hlin : ∀ a b c d : ZMod 2,
      a • (1 : L) + b • ω + c • ω ^ 2 + d • ω ^ 3 = 0 →
      a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
    intro a b c d hcomb
    have hvec := Fintype.linearIndependent_iff.mp hβ_li ![a, b, c, d]
      (by simpa [β, Fin.sum_univ_four, add_assoc] using hcomb)
    exact ⟨hvec 0, hvec 1, hvec 2, hvec 3⟩
  have hpow5 : ω ^ 5 = ω ^ 2 + ω := by linear_combination ω * hω
  have hpow6 : ω ^ 6 = ω ^ 3 + ω ^ 2 := by linear_combination ω ^ 2 * hω
  have hpow7 : ω ^ 7 = ω ^ 3 + ω + 1 := by linear_combination (ω ^ 3 + 1) * hω
  have hpow8 : ω ^ 8 = ω ^ 2 + 1 := by linear_combination (ω ^ 4 + ω + 1) * hω + ω * h2
  have hpow9 : ω ^ 9 = ω ^ 3 + ω := by linear_combination ω * hpow8
  have hpow10 : ω ^ 10 = ω ^ 2 + ω + 1 := by linear_combination ω * hpow9 + hω
  have hpow11 : ω ^ 11 = ω ^ 3 + ω ^ 2 + ω := by linear_combination ω * hpow10
  have hpow12 : ω ^ 12 = ω ^ 3 + ω ^ 2 + ω + 1 := by linear_combination ω * hpow11 + hω
  have hpow13 : ω ^ 13 = ω ^ 3 + ω ^ 2 + 1 := by
    linear_combination ω * hpow12 + hω + ω * h2
  have hpow14 : ω ^ 14 = ω ^ 3 + 1 := by
    linear_combination ω * hpow13 + hω + ω * h2
  have hpow15 : ω ^ 15 = 1 := by
    linear_combination ω * hpow14 + hω + ω * h2
  have hne : ∀ n : ℕ, 1 ≤ n → n < 15 → ω ^ n ≠ 1 := by
    intro n hn1 hn15 hEq
    have hsub : ω ^ n + 1 = 0 := by linear_combination hEq + h2
    interval_cases n
    · have ⟨h0, _, _, _⟩ := hlin 1 1 0 0 (by simpa [add_comm] using hsub); exact one_ne_zero h0
    · have ⟨h0, _, _, _⟩ := hlin 1 0 1 0 (by simpa [add_comm] using hsub); exact one_ne_zero h0
    · have ⟨h0, _, _, _⟩ := hlin 1 0 0 1 (by simpa [add_comm] using hsub); exact one_ne_zero h0
    · have ⟨_, h1, _, _⟩ := hlin 0 1 0 0 (by
        simp only [one_smul, zero_smul, zero_add, add_zero]; linear_combination hsub - hω - h2)
      exact one_ne_zero h1
    · have ⟨h0, _, _, _⟩ := hlin 1 1 1 0 (by
        simp only [one_smul, zero_smul, add_zero]; linear_combination hsub - hpow5)
      exact one_ne_zero h0
    · have ⟨h0, _, _, _⟩ := hlin 1 0 1 1 (by
        simp only [one_smul, zero_smul, add_zero]; linear_combination hsub - hpow6)
      exact one_ne_zero h0
    · have ⟨_, h1, _, _⟩ := hlin 0 1 0 1 (by
        simp only [one_smul, zero_smul, zero_add, add_zero]; linear_combination hsub - hpow7 - h2)
      exact one_ne_zero h1
    · have ⟨_, _, h2c, _⟩ := hlin 0 0 1 0 (by
        simp only [one_smul, zero_smul, zero_add, add_zero]; linear_combination hsub - hpow8 - h2)
      exact one_ne_zero h2c
    · have ⟨h0, _, _, _⟩ := hlin 1 1 0 1 (by
        simp only [one_smul, zero_smul, add_zero]; linear_combination hsub - hpow9)
      exact one_ne_zero h0
    · have ⟨_, h1, _, _⟩ := hlin 0 1 1 0 (by
        simp only [one_smul, zero_smul, zero_add, add_zero]; linear_combination hsub - hpow10 - h2)
      exact one_ne_zero h1
    · have ⟨h0, _, _, _⟩ := hlin 1 1 1 1 (by
        simp only [one_smul]; linear_combination hsub - hpow11)
      exact one_ne_zero h0
    · have ⟨_, h1, _, _⟩ := hlin 0 1 1 1 (by
        simp only [one_smul, zero_smul, zero_add]; linear_combination hsub - hpow12 - h2)
      exact one_ne_zero h1
    · have ⟨_, _, h2c, _⟩ := hlin 0 0 1 1 (by
        simp only [one_smul, zero_smul, zero_add]; linear_combination hsub - hpow13 - h2)
      exact one_ne_zero h2c
    · have ⟨_, _, _, h3c⟩ := hlin 0 0 0 1 (by
        simp only [one_smul, zero_smul, zero_add]; linear_combination hsub - hpow14 - h2)
      exact one_ne_zero h3c
  exact ⟨⟨hpow15, hne⟩, α, hsd, hα0, hα1, hα2, hα3⟩

/-- **Example 3.1 ($e = 0, 1, 2, 3$ verification)** (Section 3, lines 243–291):
Let $L$ be a degree-$4$ extension of $\mathbb{F}_2 = \mathrm{ZMod}\ 2$ equipped with a self-dual
basis $\boldsymbol{\alpha} : \mathrm{Module.Basis}\ (\mathrm{Fin}\ 4)\ (\mathrm{ZMod}\ 2)\ L$, and
let $G = \text{gabidulinGeneratorMatrix } (\mathrm{ZMod}\ 2)\ \alpha\ 2$ be the generator matrix of
$G_2(\boldsymbol{\alpha})$. Then:
1. For $e = 0$ (lines 245–248): $G G^\top = I_2$ is non-singular, $G_2(\boldsymbol{\alpha})$ is
   Euclidean LCD (`IsGaloisLCD (ZMod 2) 0`), and
   $\dim_L(\mathrm{Hull}_0(G_2(\boldsymbol{\alpha}))) = 0$.
2. For $e = 1$ (lines 249–264): $\mathrm{rk}\begin{pmatrix} G \\ G^{\perp_1} \end{pmatrix} = 3$ and
   $\dim_L(\mathrm{Hull}_1(G_2(\boldsymbol{\alpha}))) = 1 = \min(4 - 2, 1)$.
3. For $e = 2$ (lines 266–274): $G \overline{G}^\top = 0$, $G_2(\boldsymbol{\alpha})$ is Hermitian
   ($2$-Galois) self-dual (`IsGaloisSelfDual (ZMod 2) 2`), and
   $\dim_L(\mathrm{Hull}_2(G_2(\boldsymbol{\alpha}))) = 2$.
4. For $e = 3$ (lines 275–290): $\mathrm{rk}\begin{pmatrix} G \\ G^{\perp_3} \end{pmatrix} = 3$ and
   $\dim_L(\mathrm{Hull}_3(G_2(\boldsymbol{\alpha}))) = 1 = \min(4 - 3, 2)$. -/
theorem example3_1_verification {L : Type*} [Field L] [Finite L] [Algebra (ZMod 2) L]
    {α : Module.Basis (Fin 4) (ZMod 2) L} (hα : IsSelfDualBasis α) :
    let G := gabidulinGeneratorMatrix (ZMod 2) α 2
    let C := RankMetric.gabidulinCode (ZMod 2) α 2
    (G * Gᵀ = 1 ∧ IsGaloisLCD (ZMod 2) 0 C ∧ galoisHullDim (ZMod 2) 0 C = 0) ∧
    ((Matrix.fromRows G (gabidulinGaloisDualMatrix (ZMod 2) α 2 1)).rank = 3 ∧
      galoisHullDim (ZMod 2) 1 C = 1) ∧
    (matrixGaloisMul (ZMod 2) 2 G G = 0 ∧ IsGaloisSelfDual (ZMod 2) 2 C ∧
      galoisHullDim (ZMod 2) 2 C = 2) ∧
    ((Matrix.fromRows G (gabidulinGaloisDualMatrix (ZMod 2) α 2 3)).rank = 3 ∧
      galoisHullDim (ZMod 2) 3 C = 1) := by
  have : FiniteDimensional (ZMod 2) L := Module.Finite.of_finite
  have hm : Module.finrank (ZMod 2) L = 4 := by
    rw [Module.finrank_eq_card_basis α, Fintype.card_fin]
  dsimp only
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · ext r s; rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [gabidulinGeneratorMatrix_apply, Matrix.transpose_apply]
    have hdot := dotProduct_frobeniusVec_of_isDualBasis (K := ZMod 2) hα.isDualBasis
      ⟨(r : ℕ), by omega⟩ ⟨(s : ℕ), by omega⟩
    simpa [dotProduct, Fin.ext_iff] using hdot
  · exact (isGaloisLCD_gabidulinCode_iff hα (by decide) (by omega) (by omega)).mpr rfl
  · rw [galoisHullDim_gabidulinCode_of_le hα (by omega) (by decide), hm]; rfl
  · rw [rank_fromRows_gabidulin_galoisDual_of_le α (by omega) (by decide), hm]; rfl
  · rw [galoisHullDim_gabidulinCode_of_le hα (by omega) (by decide), hm]; rfl
  · rw [← isGaloisSelfOrthogonal_iff_matrixGaloisMul_eq_zero
      (isGeneratorMatrix_gabidulinGeneratorMatrix (ZMod 2) α 2),
      isGaloisSelfOrthogonal_gabidulinCode_iff_between hα (by omega) (by omega)]
    omega
  · exact (isGaloisSelfDual_gabidulinCode_half_iff hα (by rw [hm]; decide) (by omega)
      (by omega)).mpr (by omega)
  · rw [galoisHullDim_gabidulinCode_of_le hα (by omega) (by decide), hm]; rfl
  · rw [rank_fromRows_gabidulin_galoisDual_of_gt α (by decide) (by omega), hm]; rfl
  · rw [galoisHullDim_gabidulinCode_of_gt hα (by decide) (by omega), hm]; rfl

/-- **Concrete instantiation of Example 3.1 and non-vacuity of both errata counterexamples**:
On the concrete field $\mathbb{F}_{2^4} = \mathbb{F}_2[X] / (X^4 + X + 1)$
(`AdjoinRoot example3_1_poly`) with $\omega = \bar{X}$ satisfying $\omega^4 = \omega + 1$:
1. $\omega$ is a primitive element of $\mathbb{F}_{2^4}$ of order $15$.
2. $\boldsymbol{\alpha} = (1 + \omega^3, \omega + \omega^3, \omega^2 + \omega^3,
   \omega + \omega^2 + \omega^3)$ is a self-dual $\mathbb{F}_2$-basis of $\mathbb{F}_{2^4}$.
3. All four hull evaluations ($e = 0, 1, 2, 3$) of Example 3.1 hold for $G_2(\boldsymbol{\alpha})$.
4. Both errata counterexamples (`counterexample_lemma3_2_part2_without_dim_eq_half` for Lemma 3.2(2)
   and `leftGaloisDual_ne_galoisDual_example3_1` for the left-orthogonal $e$-Galois dual display)
   are concretely realized on this field. -/
theorem example3_1_concrete_and_errata_nonvacuous :
    let _ : Fact (Irreducible example3_1_poly) := ⟨irreducible_example3_1_poly⟩
    let L := AdjoinRoot example3_1_poly
    have _ : Finite L := by
      have : Module.Finite (ZMod 2) L :=
        (AdjoinRoot.powerBasis' example3_1_poly_monic).finite
      exact Module.finite_of_finite (ZMod 2)
    let ω : L := AdjoinRoot.root example3_1_poly
    ω ^ 4 = ω + 1 ∧
    (ω ^ 15 = 1 ∧ ∀ n : ℕ, 1 ≤ n → n < 15 → ω ^ n ≠ 1) ∧
    ∃ α : Module.Basis (Fin 4) (ZMod 2) L,
      IsSelfDualBasis α ∧
      α 0 = 1 + ω ^ 3 ∧ α 1 = ω + ω ^ 3 ∧ α 2 = ω ^ 2 + ω ^ 3 ∧ α 3 = ω + ω ^ 2 + ω ^ 3 ∧
      (let G := gabidulinGeneratorMatrix (ZMod 2) α 2
       let C := RankMetric.gabidulinCode (ZMod 2) α 2
       (G * Gᵀ = 1 ∧ IsGaloisLCD (ZMod 2) 0 C ∧ galoisHullDim (ZMod 2) 0 C = 0) ∧
       ((Matrix.fromRows G (gabidulinGaloisDualMatrix (ZMod 2) α 2 1)).rank = 3 ∧
         galoisHullDim (ZMod 2) 1 C = 1) ∧
       (matrixGaloisMul (ZMod 2) 2 G G = 0 ∧ IsGaloisSelfDual (ZMod 2) 2 C ∧
         galoisHullDim (ZMod 2) 2 C = 2) ∧
       ((Matrix.fromRows G (gabidulinGaloisDualMatrix (ZMod 2) α 2 3)).rank = 3 ∧
         galoisHullDim (ZMod 2) 3 C = 1)) ∧
      (Even (Fintype.card (Fin 4)) ∧
        LinearIndependent L (gabidulinGeneratorMatrix (ZMod 2) α 1).row ∧
        matrixGaloisMul (ZMod 2) (Module.finrank (ZMod 2) L / 2)
          (gabidulinGeneratorMatrix (ZMod 2) α 1) (gabidulinGeneratorMatrix (ZMod 2) α 1) = 0 ∧
        ¬ IsGaloisSelfDual (ZMod 2) (Module.finrank (ZMod 2) L / 2)
          (RankMetric.gabidulinCode (ZMod 2) α 1)) ∧
      galoisDual (ZMod 2) (Module.finrank (ZMod 2) L - 1)
        (RankMetric.gabidulinCode (ZMod 2) α 2) ≠
        galoisDual (ZMod 2) 1 (RankMetric.gabidulinCode (ZMod 2) α 2) := by
  let _ : Fact (Irreducible example3_1_poly) := ⟨irreducible_example3_1_poly⟩
  let L := AdjoinRoot example3_1_poly
  have _ : Module.Finite (ZMod 2) L := (AdjoinRoot.powerBasis' example3_1_poly_monic).finite
  have _ : Finite L := Module.finite_of_finite (ZMod 2)
  let ω : L := AdjoinRoot.root example3_1_poly
  have hm : Module.finrank (ZMod 2) L = 4 := by
    rw [(AdjoinRoot.powerBasis' example3_1_poly_monic).finrank, AdjoinRoot.powerBasis'_dim,
      example3_1_poly_natDegree]
  have h2 : (2 : L) = 0 := by
    have h2Z : (2 : ZMod 2) = 0 := by decide
    rw [← map_ofNat (algebraMap (ZMod 2) L) 2, h2Z, map_zero]
  have hω : ω ^ 4 = ω + 1 := by
    have hroot : Polynomial.aeval ω (X ^ 4 + X + 1 : (ZMod 2)[X]) = 0 :=
      ((congrArg (Polynomial.aeval ω) example3_1_poly_def).symm.trans
        (AdjoinRoot.aeval_eq example3_1_poly)).trans AdjoinRoot.mk_self
    simp only [map_add, map_pow, map_one, Polynomial.aeval_X] at hroot
    linear_combination hroot - (ω + 1) * h2
  obtain ⟨hprim, α, hα, hα0, hα1, hα2, hα3⟩ := example3_1_selfDualBasis_of_root hm hω
  exact ⟨hω, hprim, α, hα, hα0, hα1, hα2, hα3, example3_1_verification hα,
    counterexample_lemma3_2_part2_without_dim_eq_half hα hm,
    leftGaloisDual_ne_galoisDual_example3_1 hα hm⟩

end Example3_1

/-! ### 2. Solution to Problem 3.1 (`\label{prob}`) and Example 3.2 -/

section Problem3_1AndExample3_2

/-- **Solution to Problem 3.1 of `arXiv:2211.05068v1` (`\label{prob}`)** (Section 3,
lines 296–304): Let $K$ and $L$ be finite fields with $q = \mathrm{Nat.card}\ K$ and
$m = [L : K]$ such that $q$ is even or both $q$ and $m$ are odd. Then for **every** dimension
$0 \le k \le m$ (and in particular in the large-dimension regime
$\lfloor \frac{p^e + m}{p^e + 1} \rfloor < k \le \lfloor \frac{m}{2} \rfloor$ posed in
Problem 3.1) and every $0 \le e < m$, there exists a self-dual basis
$\boldsymbol{\alpha} : \mathrm{Module.Basis}\ (\mathrm{Fin}\ m)\ K\ L$ such that for
$1 \le k \le m$ the Gabidulin code $G_k(\boldsymbol{\alpha})$ is an $[m, k, m - k + 1]_L$ MDS
code whose $e$-Galois hull dimension is explicitly given by Theorem 3.1. -/
theorem solution_problem_3_1 (K L : Type*) [Field K] [Fintype K] [Field L] [Finite L]
    [Algebra K L] [DecidableEq L]
    (hparity : Even (Nat.card K) ∨ (Odd (Nat.card K) ∧ Odd (Module.finrank K L))) :
    ∃ α : Module.Basis (Fin (Module.finrank K L)) K L,
      IsSelfDualBasis α ∧
      ∀ k : ℕ, k ≤ Module.finrank K L →
        Module.finrank L (RankMetric.gabidulinCode K α k) = k ∧
        (1 ≤ k → IsMDS (RankMetric.gabidulinCode K α k) ∧
          Set.hammingMinDist
            (RankMetric.gabidulinCode K α k : Set (Fin (Module.finrank K L) → L)) =
            Module.finrank K L - k + 1) ∧
        ∀ e : ℕ, e < Module.finrank K L →
          galoisHullDim K e (RankMetric.gabidulinCode K α k) =
            if e ≤ k then min (Module.finrank K L - k) e
            else min (Module.finrank K L - e) k := by
  obtain ⟨α, hα⟩ := (exists_isSelfDualBasis_iff K L).mpr hparity
  refine ⟨α, hα, fun k hk ↦ ⟨finrank_gabidulinCode α hk,
    fun hk1 ↦ ⟨isMDS_gabidulinCode α hk1 hk, ?_⟩,
    fun e he ↦ galoisHullDim_gabidulinCode_of_isSelfDualBasis hα hk he⟩⟩
  simpa using hammingMinDist_gabidulinCode α hk1 hk

/-- **Example 3.2 threshold computations** (Section 3, lines 307–309): For $p = q = 3$ and
$m = 15$, the GRS dimension threshold $\lfloor \frac{p^e + m}{p^e + 1} \rfloor$ equals:
* $1$ for every $e \ge 3$,
* $2$ for $e = 2$, and
* $4$ for $e = 1$. -/
theorem example3_2_thresholds :
    (∀ e : ℕ, 3 ≤ e → (3 ^ e + 15) / (3 ^ e + 1) = 1) ∧
    (3 ^ 2 + 15) / (3 ^ 2 + 1) = 2 ∧
    (3 ^ 1 + 15) / (3 ^ 1 + 1) = 4 := by
  refine ⟨fun e he ↦ ?_, by decide, by decide⟩
  have h27 : 27 ≤ 3 ^ e :=
    (show 27 = 3 ^ 3 by decide) ▸ Nat.pow_le_pow_right (by decide) he
  exact Nat.div_eq_of_lt_le (by omega) (by omega)

/-- **Example 3.2 of `arXiv:2211.05068v1`** (Section 3, lines 307–309): For any degree-$15$
extension $L$ of $\mathbb{F}_3 = \mathrm{ZMod}\ 3$ ($q^m = 3^{15}, m = 15$), Lemma 2.1 guarantees a
self-dual basis $\boldsymbol{\alpha}$ of $L$ over $\mathbb{F}_3$, and for every dimension
$1 \le k \le 15$, $G_k(\boldsymbol{\alpha})$ is a $[15, k, 16 - k]_L$ MDS code whose $e$-Galois
hull dimension is given by Theorem 3.1 — exceeding the GRS dimension bound
$\lfloor \frac{3^e + 15}{3^e + 1} \rfloor$ whenever $k > 1$ (for $e \ge 3$), $k > 2$ (for $e = 2$),
or $k > 4$ (for $e = 1$). -/
theorem example3_2_gabidulin (L : Type*) [Field L] [Finite L] [Algebra (ZMod 3) L]
    [DecidableEq L] (hm : Module.finrank (ZMod 3) L = 15) :
    ∃ α : Module.Basis (Fin (Module.finrank (ZMod 3) L)) (ZMod 3) L,
      IsSelfDualBasis α ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ 15 →
        IsMDS (RankMetric.gabidulinCode (ZMod 3) α k) ∧
        Module.finrank L (RankMetric.gabidulinCode (ZMod 3) α k) = k ∧
        (1 < k → ∀ e : ℕ, 3 ≤ e → (3 ^ e + 15) / (3 ^ e + 1) < k) ∧
        (2 < k → (3 ^ 2 + 15) / (3 ^ 2 + 1) < k) ∧
        (4 < k → (3 ^ 1 + 15) / (3 ^ 1 + 1) < k) ∧
        ∀ e : ℕ, e < 15 →
          galoisHullDim (ZMod 3) e (RankMetric.gabidulinCode (ZMod 3) α k) =
            if e ≤ k then min (15 - k) e else min (15 - e) k := by
  have hparity : Even (Nat.card (ZMod 3)) ∨
      (Odd (Nat.card (ZMod 3)) ∧ Odd (Module.finrank (ZMod 3) L)) := by
    right; rw [Nat.card_zmod, hm]; exact ⟨by decide, by decide⟩
  obtain ⟨α, hα, hprops⟩ := solution_problem_3_1 (ZMod 3) L hparity
  obtain ⟨ht3, ht2, ht1⟩ := example3_2_thresholds
  refine ⟨α, hα, fun k hk1 hk15 ↦ ?_⟩
  have hkm : k ≤ Module.finrank (ZMod 3) L := hm ▸ hk15
  obtain ⟨hdim, hmds, hhull⟩ := hprops k hkm
  refine ⟨(hmds hk1).1, hdim, fun hk e he ↦ by rw [ht3 e he]; omega,
    fun hk ↦ by rw [ht2]; omega, fun hk ↦ by rw [ht1]; omega, fun e he15 ↦ ?_⟩
  have hem : e < Module.finrank (ZMod 3) L := hm ▸ he15
  simpa [hm] using hhull e hem

/-- Concrete instantiation of **Example 3.2** on Mathlib's `GaloisField 3 15`, confirming
non-vacuity of the degree-$15$ ternary extension hypothesis. -/
theorem example3_2_gabidulin_concrete :
    let _ : DecidableEq (GaloisField 3 15) := Classical.decEq _
    ∃ α : Module.Basis (Fin (Module.finrank (ZMod 3) (GaloisField 3 15)))
        (ZMod 3) (GaloisField 3 15),
      IsSelfDualBasis α ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ 15 →
        IsMDS (RankMetric.gabidulinCode (ZMod 3) α k) ∧
        Module.finrank (GaloisField 3 15) (RankMetric.gabidulinCode (ZMod 3) α k) = k ∧
        (1 < k → ∀ e : ℕ, 3 ≤ e → (3 ^ e + 15) / (3 ^ e + 1) < k) ∧
        (2 < k → (3 ^ 2 + 15) / (3 ^ 2 + 1) < k) ∧
        (4 < k → (3 ^ 1 + 15) / (3 ^ 1 + 1) < k) ∧
        ∀ e : ℕ, e < 15 →
          galoisHullDim (ZMod 3) e (RankMetric.gabidulinCode (ZMod 3) α k) =
            if e ≤ k then min (15 - k) e else min (15 - e) k := by
  let _ : DecidableEq (GaloisField 3 15) := Classical.decEq _
  exact example3_2_gabidulin (GaloisField 3 15)
    (GaloisField.finrank (p := 3) (n := 15) (by decide))

end Problem3_1AndExample3_2

end

end Papers.arxiv_2211_05068
