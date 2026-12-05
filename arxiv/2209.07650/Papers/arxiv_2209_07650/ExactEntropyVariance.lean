module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Eduarda T. C. Chagas, Alejandro C. Frery, Juliana Gambini, Magdalena M. Lucini, Heitor S. Ramos,
and Andrea A. Rey, "Statistical Properties of the Entropy from Ordinal Patterns",
arXiv:2209.07650 (v1), https://arxiv.org/abs/2209.07650v1. Original paper copyright (c) 2022 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2209_07650.ExactEntropyMoments
public import TauCeti.Probability.Distributions.Multinomial.Basic

/-!
# Exact Finite-Sample Variance of Empirical Shannon Entropy (`arXiv:2209.07650`, Section 3.2b)

This module completes Section 3.2 of Chagas, Frery, Gambini, Lucini, Ramos, and Rey
(*"Statistical Properties of the Entropy from Ordinal Patterns"*, `arXiv:2209.07650v1`) by proving
Hutcheson and Shenton's repaired exact finite-sample variance identity (`Eq:ExactVarH`):
`Var[H(p̂); multinomialMeasure n p] = exactEntropyVar n p` for every sample size `n : ℕ`.

## Main declarations

- `Papers.arxiv_2209_07650.variance_finiteShannonEntropy_multinomialFreq`: exact
  finite-sample variance theorem `Var[H(p̂); multinomialMeasure n p] = exactEntropyVar n p`.

## Source correspondence

- `main.tex` (`\label{Sec:Exact}`,
  lines 239–249): `variance_finiteShannonEntropy_multinomialFreq`.

## Formalization Notes

- In `Eq:ExactVarH` (`main.tex:247`), the off-diagonal trinomial factor inside the second sum is
  printed as `p_\ell^{n-a-b-1} (1 - p_\ell)^{a+1} (1 - p_\ell p_j)^b` instead of
  `p_\ell^{n-a-b-1} p_j^{a+1} (1 - p_\ell - p_j)^b`; `variance_finiteShannonEntropy_multinomialFreq`
  establishes exact equality with the repaired expression `exactEntropyVar n p`.
-/

@[expose] public section

noncomputable section

open Convexity Filter InformationTheory MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2209_07650

section ExactVariance

variable {ι : Type*}

private lemma sum_add_sum_offDiag [Fintype ι] (f : ι → ι → ℝ) :
    (∑ l : ι, f l l) + (∑ x ∈ (Finset.univ : Finset ι).offDiag, f x.1 x.2) =
      ∑ l : ι, ∑ j : ι, f l j := by
  classical
  rw [← Fintype.sum_prod_type' f, ← Finset.univ_product_univ,
    ← Finset.sum_filter_add_sum_filter_not
      ((Finset.univ : Finset ι) ×ˢ (Finset.univ : Finset ι)) (fun x ↦ x.1 = x.2)]
  congr 1
  · refine Finset.sum_bij' (fun l _ ↦ (l, l)) (fun x _ ↦ x.1)
      (fun _ _ ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, rfl⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ rfl)
      (fun x hx ↦ Prod.ext rfl (Finset.mem_filter.mp hx).2) (fun _ _ ↦ rfl)
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext ⟨a, b⟩
    simp [Finset.mem_offDiag]

private lemma offDiag_trinomial_log_decomp [Fintype ι]
    (n : ℕ) (hn : 2 ≤ n) (p : Convexity.StdSimplex ℝ≥0 ι) :
    (∑ x ∈ (Finset.univ : Finset ι).offDiag,
        (n : ℝ)⁻¹ ^ 2 *
          ∫ k : ι → ℕ,
            ((k x.1 : ℝ) * Real.log (k x.1 : ℝ)) *
              ((k x.2 : ℝ) * Real.log (k x.2 : ℝ)) ∂multinomialMeasure n p) =
      (∑ m ∈ Finset.Icc 2 n,
          (((n - 1 : ℕ) : ℝ) / (n : ℝ)) * ((n - 2).choose (m - 1) : ℝ) *
            (∑ l : ι, (p.weights l : ℝ) ^ m * (1 - (p.weights l : ℝ)) ^ (n - m)) *
            Real.log (m : ℝ) ^ 2) -
        (((n - 1 : ℕ) : ℝ) / (n : ℝ)) *
          ∑ b ∈ Finset.range (n - 2),
            (Nat.choose (n - 2) b : ℝ) *
              ∑ a ∈ Finset.range ((n - b - 2) / 2 + 1),
                (Nat.choose (n - b - 2) a : ℝ) *
                  (∑ x ∈ (Finset.univ : Finset ι).offDiag,
                    (p.weights x.1 : ℝ) ^ (n - a - b - 1) *
                      (p.weights x.2 : ℝ) ^ (a + 1) *
                      (1 - (p.weights x.1 : ℝ) - (p.weights x.2 : ℝ)) ^ b) *
                  Real.log (((n - a - b - 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ)) ^ 2 := by
  have hsingle : ∀ x ∈ (Finset.univ : Finset ι).offDiag,
      (n : ℝ)⁻¹ ^ 2 *
        ∫ k : ι → ℕ,
          ((k x.1 : ℝ) * Real.log (k x.1 : ℝ)) *
            ((k x.2 : ℝ) * Real.log (k x.2 : ℝ)) ∂multinomialMeasure n p =
      (((n - 1 : ℕ) : ℝ) / (n : ℝ)) *
        ∑ b ∈ Finset.range (n - 2), (Nat.choose (n - 2) b : ℝ) *
          ∑ a ∈ Finset.range (n - b - 1), (Nat.choose (n - b - 2) a : ℝ) *
            (p.weights x.1 : ℝ) ^ (n - a - b - 1) * (p.weights x.2 : ℝ) ^ (a + 1) *
            (1 - (p.weights x.1 : ℝ) - (p.weights x.2 : ℝ)) ^ b *
            Real.log ((n - a - b - 1 : ℕ) : ℝ) * Real.log ((a + 1 : ℕ) : ℝ) := by
    rintro ⟨l, j⟩ hx
    rw [Finset.mem_offDiag] at hx
    exact integral_mul_log_pair_multinomialMeasure n hn p hx.2.2
  rw [Finset.sum_congr rfl hsingle, ← Finset.mul_sum]
  have hcomm :
      (∑ x ∈ (Finset.univ : Finset ι).offDiag,
        ∑ b ∈ Finset.range (n - 2), (Nat.choose (n - 2) b : ℝ) *
          ∑ a ∈ Finset.range (n - b - 1), (Nat.choose (n - b - 2) a : ℝ) *
            (p.weights x.1 : ℝ) ^ (n - a - b - 1) * (p.weights x.2 : ℝ) ^ (a + 1) *
            (1 - (p.weights x.1 : ℝ) - (p.weights x.2 : ℝ)) ^ b *
            Real.log ((n - a - b - 1 : ℕ) : ℝ) * Real.log ((a + 1 : ℕ) : ℝ)) =
      ∑ b ∈ Finset.range (n - 2),
        ∑ a ∈ Finset.range (n - b - 1),
          ((n - 2).choose b : ℝ) * ((n - b - 2).choose a : ℝ) *
            (∑ x ∈ (Finset.univ : Finset ι).offDiag,
              (p.weights x.1 : ℝ) ^ (n - a - b - 1) * (p.weights x.2 : ℝ) ^ (a + 1) *
                (1 - (p.weights x.1 : ℝ) - (p.weights x.2 : ℝ)) ^ b) *
            Real.log ((n - a - b - 1 : ℕ) : ℝ) * Real.log ((a + 1 : ℕ) : ℝ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hrhs_pull :
        (∑ a ∈ Finset.range (n - b - 1),
          ((n - 2).choose b : ℝ) * ((n - b - 2).choose a : ℝ) *
            (∑ x ∈ (Finset.univ : Finset ι).offDiag,
              (p.weights x.1 : ℝ) ^ (n - a - b - 1) * (p.weights x.2 : ℝ) ^ (a + 1) *
                (1 - (p.weights x.1 : ℝ) - (p.weights x.2 : ℝ)) ^ b) *
            Real.log ((n - a - b - 1 : ℕ) : ℝ) * Real.log ((a + 1 : ℕ) : ℝ)) =
        ((n - 2).choose b : ℝ) *
          ∑ a ∈ Finset.range (n - b - 1),
            ∑ x ∈ (Finset.univ : Finset ι).offDiag,
              ((n - b - 2).choose a : ℝ) *
                (p.weights x.1 : ℝ) ^ (n - a - b - 1) * (p.weights x.2 : ℝ) ^ (a + 1) *
                (1 - (p.weights x.1 : ℝ) - (p.weights x.2 : ℝ)) ^ b *
                Real.log ((n - a - b - 1 : ℕ) : ℝ) * Real.log ((a + 1 : ℕ) : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    rw [← Finset.mul_sum, hrhs_pull]
    congr 1
    exact Finset.sum_comm
  rw [hcomm]
  let P3 : ℕ → ℕ → ℕ → ℝ := fun b r s ↦
    ∑ x ∈ (Finset.univ : Finset ι).offDiag,
      (p.weights x.1 : ℝ) ^ r * (p.weights x.2 : ℝ) ^ s *
        (1 - (p.weights x.1 : ℝ) - (p.weights x.2 : ℝ)) ^ b
  have hP3_symm : ∀ b r s : ℕ, P3 b r s = P3 b s r := by
    intro b r s
    dsimp only [P3]
    refine Finset.sum_bij' (fun x _ ↦ (x.2, x.1)) (fun x _ ↦ (x.2, x.1))
      (fun x hx ↦ ?_) (fun x hx ↦ ?_) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun x _ ↦ ?_)
    · rw [Finset.mem_offDiag] at hx ⊢
      exact ⟨hx.2.1, hx.1, hx.2.2.symm⟩
    · rw [Finset.mem_offDiag] at hx ⊢
      exact ⟨hx.2.1, hx.1, hx.2.2.symm⟩
    · have hsub : 1 - (p.weights x.1 : ℝ) - (p.weights x.2 : ℝ) =
          1 - (p.weights x.2 : ℝ) - (p.weights x.1 : ℝ) := by ring
      rw [hsub]
      ring
  have hlog_id : ∀ b ∈ Finset.range (n - 2), ∀ a ∈ Finset.range (n - b - 1),
      2 * (Real.log ((n - a - b - 1 : ℕ) : ℝ) * Real.log ((a + 1 : ℕ) : ℝ)) =
        Real.log ((n - a - b - 1 : ℕ) : ℝ) ^ 2 + Real.log ((a + 1 : ℕ) : ℝ) ^ 2 -
          Real.log (((n - a - b - 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ)) ^ 2 := by
    intro b hb a ha
    rw [Finset.mem_range] at hb ha
    have hr_pos : (0 : ℝ) < ((n - a - b - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hs_pos : (0 : ℝ) < ((a + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [Real.log_div hr_pos.ne' hs_pos.ne']
    ring
  have hS1_eq_S2 : ∀ b ∈ Finset.range (n - 2),
      (∑ a ∈ Finset.range (n - b - 1),
        ((n - b - 2).choose a : ℝ) * P3 b (n - a - b - 1) (a + 1) *
          Real.log ((a + 1 : ℕ) : ℝ) ^ 2) =
      ∑ a ∈ Finset.range (n - b - 1),
        ((n - b - 2).choose a : ℝ) * P3 b (n - a - b - 1) (a + 1) *
          Real.log ((n - a - b - 1 : ℕ) : ℝ) ^ 2 := by
    intro b hb
    rw [Finset.mem_range] at hb
    refine Finset.sum_bij' (fun a _ ↦ n - b - 2 - a) (fun a _ ↦ n - b - 2 - a)
      (fun a ha ↦ ?_) (fun a ha ↦ ?_) (fun a ha ↦ ?_) (fun a ha ↦ ?_) (fun a ha ↦ ?_)
    · rw [Finset.mem_range] at ha ⊢
      omega
    · rw [Finset.mem_range] at ha ⊢
      omega
    · rw [Finset.mem_range] at ha
      omega
    · rw [Finset.mem_range] at ha
      omega
    · rw [Finset.mem_range] at ha
      have hsym : (n - b - 2).choose a = (n - b - 2).choose (n - b - 2 - a) :=
        (Nat.choose_symm (by omega)).symm
      have h1 : n - (n - b - 2 - a) - b - 1 = a + 1 := by omega
      have h2 : n - b - 2 - a + 1 = n - a - b - 1 := by omega
      rw [← hsym, h1, h2, hP3_symm b (a + 1) (n - a - b - 1)]
  have hS3_half : ∀ b ∈ Finset.range (n - 2),
      (∑ a ∈ Finset.range (n - b - 1),
        ((n - b - 2).choose a : ℝ) * P3 b (n - a - b - 1) (a + 1) *
          Real.log (((n - a - b - 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ)) ^ 2) =
      2 * ∑ a ∈ Finset.range ((n - b - 2) / 2 + 1),
        ((n - b - 2).choose a : ℝ) * P3 b (n - a - b - 1) (a + 1) *
          Real.log (((n - a - b - 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ)) ^ 2 := by
    intro b hb
    rw [Finset.mem_range] at hb
    let M : ℕ := n - b - 2
    let Q : ℕ := M / 2
    let T : ℕ → ℝ := fun a ↦
      (M.choose a : ℝ) * P3 b (n - a - b - 1) (a + 1) *
        Real.log (((n - a - b - 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ)) ^ 2
    have hTsymm : ∀ a ≤ M, T (M - a) = T a := by
      intro a haM
      dsimp only [T]
      have hsym : M.choose (M - a) = M.choose a := Nat.choose_symm haM
      have h1 : n - (M - a) - b - 1 = a + 1 := by omega
      have h2 : M - a + 1 = n - a - b - 1 := by omega
      rw [hsym, h1, h2, hP3_symm b (a + 1) (n - a - b - 1)]
      congr 1
      have hr_pos : (0 : ℝ) < ((n - a - b - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hs_pos : (0 : ℝ) < ((a + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [Real.log_div hs_pos.ne' hr_pos.ne', Real.log_div hr_pos.ne' hs_pos.ne']
      ring
    have hsplit_range : Finset.range (M + 1) =
        Finset.range (Q + 1) ∪ Finset.Icc (Q + 1) M := by
      ext a
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
      omega
    have hdisj : Disjoint (Finset.range (Q + 1)) (Finset.Icc (Q + 1) M) := by
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      rw [Finset.mem_range] at ha1
      rw [Finset.mem_Icc] at ha2
      omega
    have hM1 : n - b - 1 = M + 1 := by omega
    rw [hM1]
    change ∑ a ∈ Finset.range (M + 1), T a = 2 * ∑ a ∈ Finset.range (Q + 1), T a
    rw [hsplit_range, Finset.sum_union hdisj]
    rcases Nat.even_or_odd M with ⟨q, hMq⟩ | ⟨q, hMq⟩
    · have hQq : Q = q := by omega
      have hTq0 : T q = 0 := by
        dsimp only [T]
        have heq_num : n - q - b - 1 = q + 1 := by omega
        rw [heq_num, div_self (Nat.cast_pos.mpr (by omega)).ne', Real.log_one]
        simp
      have hupper : ∑ a ∈ Finset.Icc (Q + 1) M, T a = ∑ a ∈ Finset.range q, T a := by
        refine Finset.sum_bij' (fun a _ ↦ M - a) (fun a _ ↦ M - a)
          (fun a ha ↦ ?_) (fun a ha ↦ ?_) (fun a ha ↦ ?_) (fun a ha ↦ ?_) (fun a ha ↦ ?_)
        · rw [Finset.mem_Icc] at ha
          rw [Finset.mem_range]
          omega
        · rw [Finset.mem_range] at ha
          rw [Finset.mem_Icc]
          omega
        · rw [Finset.mem_Icc] at ha
          omega
        · rw [Finset.mem_range] at ha
          omega
        · rw [Finset.mem_Icc] at ha
          exact (hTsymm a ha.2).symm
      rw [hupper, hQq, Finset.sum_range_succ, hTq0, add_zero]
      ring
    · have hQq : Q = q := by omega
      have hupper : ∑ a ∈ Finset.Icc (Q + 1) M, T a = ∑ a ∈ Finset.range (Q + 1), T a := by
        refine Finset.sum_bij' (fun a _ ↦ M - a) (fun a _ ↦ M - a)
          (fun a ha ↦ ?_) (fun a ha ↦ ?_) (fun a ha ↦ ?_) (fun a ha ↦ ?_) (fun a ha ↦ ?_)
        · rw [Finset.mem_Icc] at ha
          rw [Finset.mem_range]
          omega
        · rw [Finset.mem_range] at ha
          rw [Finset.mem_Icc]
          omega
        · rw [Finset.mem_Icc] at ha
          omega
        · rw [Finset.mem_range] at ha
          omega
        · rw [Finset.mem_Icc] at ha
          exact (hTsymm a ha.2).symm
      rw [hupper]
      ring
  have hcombine_b : ∀ b ∈ Finset.range (n - 2),
      (∑ a ∈ Finset.range (n - b - 1),
        ((n - 2).choose b : ℝ) * ((n - b - 2).choose a : ℝ) * P3 b (n - a - b - 1) (a + 1) *
          Real.log ((n - a - b - 1 : ℕ) : ℝ) * Real.log ((a + 1 : ℕ) : ℝ)) =
      (∑ a ∈ Finset.range (n - b - 1),
        ((n - 2).choose b : ℝ) * ((n - b - 2).choose a : ℝ) * P3 b (n - a - b - 1) (a + 1) *
          Real.log ((n - a - b - 1 : ℕ) : ℝ) ^ 2) -
        ((n - 2).choose b : ℝ) *
          ∑ a ∈ Finset.range ((n - b - 2) / 2 + 1),
            ((n - b - 2).choose a : ℝ) * P3 b (n - a - b - 1) (a + 1) *
              Real.log (((n - a - b - 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ)) ^ 2 := by
    intro b hb
    have hrhs_pull :
        (∑ a ∈ Finset.range (n - b - 1),
          ((n - 2).choose b : ℝ) * ((n - b - 2).choose a : ℝ) * P3 b (n - a - b - 1) (a + 1) *
            Real.log ((n - a - b - 1 : ℕ) : ℝ) ^ 2) =
        ((n - 2).choose b : ℝ) *
          ∑ a ∈ Finset.range (n - b - 1),
            ((n - b - 2).choose a : ℝ) * P3 b (n - a - b - 1) (a + 1) *
              Real.log ((n - a - b - 1 : ℕ) : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by ring
    rw [hrhs_pull]
    have hmul2 :
        2 * (∑ a ∈ Finset.range (n - b - 1),
          ((n - 2).choose b : ℝ) * ((n - b - 2).choose a : ℝ) * P3 b (n - a - b - 1) (a + 1) *
            Real.log ((n - a - b - 1 : ℕ) : ℝ) * Real.log ((a + 1 : ℕ) : ℝ)) =
        2 * (((n - 2).choose b : ℝ) *
            (∑ a ∈ Finset.range (n - b - 1),
              ((n - b - 2).choose a : ℝ) * P3 b (n - a - b - 1) (a + 1) *
                Real.log ((n - a - b - 1 : ℕ) : ℝ) ^ 2) -
          ((n - 2).choose b : ℝ) *
            ∑ a ∈ Finset.range ((n - b - 2) / 2 + 1),
              ((n - b - 2).choose a : ℝ) * P3 b (n - a - b - 1) (a + 1) *
                Real.log (((n - a - b - 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ)) ^ 2) := by
      rw [Finset.mul_sum]
      have hterm : ∀ a ∈ Finset.range (n - b - 1),
          2 * (((n - 2).choose b : ℝ) * ((n - b - 2).choose a : ℝ) *
              P3 b (n - a - b - 1) (a + 1) *
              Real.log ((n - a - b - 1 : ℕ) : ℝ) * Real.log ((a + 1 : ℕ) : ℝ)) =
            ((n - 2).choose b : ℝ) * (((n - b - 2).choose a : ℝ) * P3 b (n - a - b - 1) (a + 1) *
              Real.log ((n - a - b - 1 : ℕ) : ℝ) ^ 2) +
            ((n - 2).choose b : ℝ) * (((n - b - 2).choose a : ℝ) * P3 b (n - a - b - 1) (a + 1) *
              Real.log ((a + 1 : ℕ) : ℝ) ^ 2) -
            ((n - 2).choose b : ℝ) * (((n - b - 2).choose a : ℝ) * P3 b (n - a - b - 1) (a + 1) *
              Real.log (((n - a - b - 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ)) ^ 2) := by
        intro a ha
        have hid := hlog_id b hb a ha
        calc
          2 * (((n - 2).choose b : ℝ) * ((n - b - 2).choose a : ℝ) *
              P3 b (n - a - b - 1) (a + 1) *
              Real.log ((n - a - b - 1 : ℕ) : ℝ) * Real.log ((a + 1 : ℕ) : ℝ))
              = ((n - 2).choose b : ℝ) * ((n - b - 2).choose a : ℝ) *
                  P3 b (n - a - b - 1) (a + 1) *
                  (2 * (Real.log ((n - a - b - 1 : ℕ) : ℝ) * Real.log ((a + 1 : ℕ) : ℝ))) := by
                    ring
          _ = ((n - 2).choose b : ℝ) * ((n - b - 2).choose a : ℝ) *
                  P3 b (n - a - b - 1) (a + 1) *
                  (Real.log ((n - a - b - 1 : ℕ) : ℝ) ^ 2 + Real.log ((a + 1 : ℕ) : ℝ) ^ 2 -
                    Real.log (((n - a - b - 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ)) ^ 2) := by
                      rw [hid]
          _ = _ := by ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
        hS1_eq_S2 b hb, hS3_half b hb]
      ring
    linarith
  have houter :
      (∑ b ∈ Finset.range (n - 2),
        ∑ a ∈ Finset.range (n - b - 1),
          ((n - 2).choose b : ℝ) * ((n - b - 2).choose a : ℝ) * P3 b (n - a - b - 1) (a + 1) *
            Real.log ((n - a - b - 1 : ℕ) : ℝ) * Real.log ((a + 1 : ℕ) : ℝ)) =
      (∑ b ∈ Finset.range (n - 2),
        ∑ a ∈ Finset.range (n - b - 1),
          ((n - 2).choose b : ℝ) * ((n - b - 2).choose a : ℝ) * P3 b (n - a - b - 1) (a + 1) *
            Real.log ((n - a - b - 1 : ℕ) : ℝ) ^ 2) -
        ∑ b ∈ Finset.range (n - 2),
          ((n - 2).choose b : ℝ) *
            ∑ a ∈ Finset.range ((n - b - 2) / 2 + 1),
              ((n - b - 2).choose a : ℝ) * P3 b (n - a - b - 1) (a + 1) *
                Real.log (((n - a - b - 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ)) ^ 2 := by
    rw [Finset.sum_congr rfl hcombine_b, Finset.sum_sub_distrib]
  rw [houter, mul_sub]
  congr 1
  rw [Finset.mul_sum]
  have hdist2 :
      (∑ b ∈ Finset.range (n - 2),
        (((n - 1 : ℕ) : ℝ) / (n : ℝ)) *
          ∑ a ∈ Finset.range (n - b - 1),
            ((n - 2).choose b : ℝ) * ((n - b - 2).choose a : ℝ) * P3 b (n - a - b - 1) (a + 1) *
              Real.log ((n - a - b - 1 : ℕ) : ℝ) ^ 2) =
      ∑ b ∈ Finset.range (n - 2),
        ∑ a ∈ Finset.range (n - b - 1),
          (((n - 1 : ℕ) : ℝ) / (n : ℝ)) *
            (((n - 2).choose b : ℝ) * ((n - b - 2).choose a : ℝ) *
              P3 b (n - a - b - 1) (a + 1) * Real.log ((n - a - b - 1 : ℕ) : ℝ) ^ 2) :=
    Finset.sum_congr rfl fun b _ ↦ Finset.mul_sum _ _ _
  rw [hdist2]
  have hu_bij :
      (∑ b ∈ Finset.range (n - 2),
        ∑ a ∈ Finset.range (n - b - 1),
          (((n - 1 : ℕ) : ℝ) / (n : ℝ)) *
            (((n - 2).choose b : ℝ) * ((n - b - 2).choose a : ℝ) *
              P3 b (n - a - b - 1) (a + 1) * Real.log ((n - a - b - 1 : ℕ) : ℝ) ^ 2)) =
      ∑ u ∈ Finset.range (n - 2),
        (((n - 1 : ℕ) : ℝ) / (n : ℝ)) * ((n - 2).choose u : ℝ) *
          Real.log ((n - 1 - u : ℕ) : ℝ) ^ 2 *
          ∑ x ∈ (Finset.univ : Finset ι).offDiag,
            (p.weights x.1 : ℝ) ^ (n - 1 - u) * (p.weights x.2 : ℝ) *
              (1 - (p.weights x.1 : ℝ)) ^ u := by
    have hu_double :
        (∑ b ∈ Finset.range (n - 2),
          ∑ a ∈ Finset.range (n - b - 1),
            (((n - 1 : ℕ) : ℝ) / (n : ℝ)) *
              (((n - 2).choose b : ℝ) * ((n - b - 2).choose a : ℝ) *
                P3 b (n - a - b - 1) (a + 1) * Real.log ((n - a - b - 1 : ℕ) : ℝ) ^ 2)) =
        ∑ u ∈ Finset.range (n - 2),
          ∑ b ∈ Finset.range (u + 1),
            (((n - 1 : ℕ) : ℝ) / (n : ℝ)) *
              (((n - 2).choose b : ℝ) * ((n - b - 2).choose (u - b) : ℝ) *
                P3 b (n - 1 - u) (u - b + 1) *
                Real.log ((n - 1 - u : ℕ) : ℝ) ^ 2) := by
      have hdrop_last :
          (∑ b ∈ Finset.range (n - 2),
            ∑ a ∈ Finset.range (n - b - 1),
              (((n - 1 : ℕ) : ℝ) / (n : ℝ)) *
                (((n - 2).choose b : ℝ) * ((n - b - 2).choose a : ℝ) *
                  P3 b (n - a - b - 1) (a + 1) * Real.log ((n - a - b - 1 : ℕ) : ℝ) ^ 2)) =
          ∑ b ∈ Finset.range (n - 2),
            ∑ a ∈ Finset.range (n - b - 2),
              (((n - 1 : ℕ) : ℝ) / (n : ℝ)) *
                (((n - 2).choose b : ℝ) * ((n - b - 2).choose a : ℝ) *
                  P3 b (n - a - b - 1) (a + 1) * Real.log ((n - a - b - 1 : ℕ) : ℝ) ^ 2) := by
        refine Finset.sum_congr rfl fun b hb ↦ ?_
        rw [Finset.mem_range] at hb
        have hnb1 : n - b - 1 = (n - b - 2) + 1 := by omega
        conv_lhs => congr; rw [hnb1]
        rw [Finset.sum_range_succ]
        have h1 : n - (n - b - 2) - b - 1 = 1 := by omega
        simp [h1]
      rw [hdrop_last, Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij'
        (fun ba _ ↦ ⟨ba.1 + ba.2, ba.1⟩)
        (fun ub _ ↦ ⟨ub.2, ub.1 - ub.2⟩)
        (fun ba hba ↦ ?_) (fun ub hub ↦ ?_) (fun ba hba ↦ ?_) (fun ub hub ↦ ?_) (fun ba hba ↦ ?_)
      · rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hba ⊢
        dsimp only
        omega
      · rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hub ⊢
        dsimp only
        refine ⟨by omega, ?_⟩
        rw [show n - ub.snd - 2 = n - 2 - ub.snd by omega]
        omega
      · rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hba
        rcases ba with ⟨b, a⟩
        simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]
        omega
      · rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hub
        rcases ub with ⟨u, b⟩
        dsimp only at hub
        simp only [Sigma.mk.inj_iff, heq_eq_eq, and_true]
        omega
      · rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hba
        have h1 : ba.1 + ba.2 - ba.1 = ba.2 := by omega
        have h2 : n - 1 - (ba.1 + ba.2) = n - ba.2 - ba.1 - 1 := by omega
        rw [h1, h2]
    rw [hu_double]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [Finset.mem_range] at hu
    have hbinom :
        (∑ b ∈ Finset.range (u + 1),
          ((n - 2).choose b : ℝ) * ((n - b - 2).choose (u - b) : ℝ) *
            P3 b (n - 1 - u) (u - b + 1)) =
        ((n - 2).choose u : ℝ) *
          ∑ x ∈ (Finset.univ : Finset ι).offDiag,
            (p.weights x.1 : ℝ) ^ (n - 1 - u) * (p.weights x.2 : ℝ) *
              (1 - (p.weights x.1 : ℝ)) ^ u := by
      have hterm_x : ∀ x : ι × ι,
          (∑ b ∈ Finset.range (u + 1),
            ((n - 2).choose b : ℝ) * ((n - b - 2).choose (u - b) : ℝ) *
              ((p.weights x.1 : ℝ) ^ (n - 1 - u) * (p.weights x.2 : ℝ) ^ (u - b + 1) *
                (1 - (p.weights x.1 : ℝ) - (p.weights x.2 : ℝ)) ^ b)) =
          ((n - 2).choose u : ℝ) *
            ((p.weights x.1 : ℝ) ^ (n - 1 - u) * (p.weights x.2 : ℝ) *
              (1 - (p.weights x.1 : ℝ)) ^ u) := by
        intro x
        have hc : ∀ b ∈ Finset.range (u + 1),
            ((n - 2).choose b : ℝ) * ((n - b - 2).choose (u - b) : ℝ) *
              ((p.weights x.1 : ℝ) ^ (n - 1 - u) * (p.weights x.2 : ℝ) ^ (u - b + 1) *
                (1 - (p.weights x.1 : ℝ) - (p.weights x.2 : ℝ)) ^ b) =
            (((n - 2).choose u : ℝ) * (p.weights x.1 : ℝ) ^ (n - 1 - u) * (p.weights x.2 : ℝ)) *
              ((u.choose b : ℝ) * (1 - (p.weights x.1 : ℝ) - (p.weights x.2 : ℝ)) ^ b *
                (p.weights x.2 : ℝ) ^ (u - b)) := by
          intro b hb
          rw [Finset.mem_range] at hb
          have hcc := choose_mul_choose_eq_choose_mul_choose (n - 2) b u (by omega) (by omega)
          have hccR : ((n - 2).choose b : ℝ) * ((n - b - 2).choose (u - b) : ℝ) =
              ((n - 2).choose u : ℝ) * (u.choose b : ℝ) := by
            rw [show n - b - 2 = n - 2 - b by omega]
            exact_mod_cast hcc
          have hpow : (p.weights x.2 : ℝ) ^ (u - b + 1) =
              (p.weights x.2 : ℝ) * (p.weights x.2 : ℝ) ^ (u - b) := by
            rw [pow_succ']
          rw [hpow]
          calc
            ((n - 2).choose b : ℝ) * ((n - b - 2).choose (u - b) : ℝ) *
                ((p.weights x.1 : ℝ) ^ (n - 1 - u) *
                  ((p.weights x.2 : ℝ) * (p.weights x.2 : ℝ) ^ (u - b)) *
                  (1 - (p.weights x.1 : ℝ) - (p.weights x.2 : ℝ)) ^ b)
                = (((n - 2).choose b : ℝ) * ((n - b - 2).choose (u - b) : ℝ)) *
                    (p.weights x.1 : ℝ) ^ (n - 1 - u) * (p.weights x.2 : ℝ) *
                    (1 - (p.weights x.1 : ℝ) - (p.weights x.2 : ℝ)) ^ b *
                    (p.weights x.2 : ℝ) ^ (u - b) := by ring
            _ = (((n - 2).choose u : ℝ) * (u.choose b : ℝ)) *
                    (p.weights x.1 : ℝ) ^ (n - 1 - u) * (p.weights x.2 : ℝ) *
                    (1 - (p.weights x.1 : ℝ) - (p.weights x.2 : ℝ)) ^ b *
                    (p.weights x.2 : ℝ) ^ (u - b) := by rw [hccR]
            _ = _ := by ring
        rw [Finset.sum_congr rfl hc, ← Finset.mul_sum]
        have hbin_eq : (∑ b ∈ Finset.range (u + 1),
            (u.choose b : ℝ) * (1 - (p.weights x.1 : ℝ) - (p.weights x.2 : ℝ)) ^ b *
              (p.weights x.2 : ℝ) ^ (u - b)) =
            (1 - (p.weights x.1 : ℝ)) ^ u := by
          have hadd := add_pow (1 - (p.weights x.1 : ℝ) - (p.weights x.2 : ℝ)) (p.weights x.2 : ℝ) u
          rw [show (1 - (p.weights x.1 : ℝ) - (p.weights x.2 : ℝ)) + (p.weights x.2 : ℝ) =
            1 - (p.weights x.1 : ℝ) by ring] at hadd
          rw [hadd]
          exact Finset.sum_congr rfl fun b _ ↦ by ring
        rw [hbin_eq]
        ring
      simp_rw [P3, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [hterm_x]
    have hterm_u :
        (∑ b ∈ Finset.range (u + 1),
          (((n - 1 : ℕ) : ℝ) / (n : ℝ)) *
            (((n - 2).choose b : ℝ) * ((n - b - 2).choose (u - b) : ℝ) *
              P3 b (n - 1 - u) (u - b + 1) *
              Real.log ((n - 1 - u : ℕ) : ℝ) ^ 2)) =
        (((n - 1 : ℕ) : ℝ) / (n : ℝ)) * ((n - 2).choose u : ℝ) *
          Real.log ((n - 1 - u : ℕ) : ℝ) ^ 2 *
          ∑ x ∈ (Finset.univ : Finset ι).offDiag,
            (p.weights x.1 : ℝ) ^ (n - 1 - u) * (p.weights x.2 : ℝ) *
              (1 - (p.weights x.1 : ℝ)) ^ u := by
      have hp_factor : ∀ b ∈ Finset.range (u + 1),
          (((n - 1 : ℕ) : ℝ) / (n : ℝ)) *
            (((n - 2).choose b : ℝ) * ((n - b - 2).choose (u - b) : ℝ) *
              P3 b (n - 1 - u) (u - b + 1) *
              Real.log ((n - 1 - u : ℕ) : ℝ) ^ 2) =
          ((((n - 1 : ℕ) : ℝ) / (n : ℝ)) * Real.log ((n - 1 - u : ℕ) : ℝ) ^ 2) *
            (((n - 2).choose b : ℝ) * ((n - b - 2).choose (u - b) : ℝ) *
              P3 b (n - 1 - u) (u - b + 1)) := fun _ _ ↦ by ring
      rw [Finset.sum_congr rfl hp_factor, ← Finset.mul_sum, hbinom]
      ring
    exact hterm_u
  rw [hu_bij]
  have hoff_collapse : ∀ u ∈ Finset.range (n - 2),
      (∑ x ∈ (Finset.univ : Finset ι).offDiag,
        (p.weights x.1 : ℝ) ^ (n - 1 - u) * (p.weights x.2 : ℝ) *
          (1 - (p.weights x.1 : ℝ)) ^ u) =
      ∑ l : ι, (p.weights l : ℝ) ^ (n - 1 - u) * (1 - (p.weights l : ℝ)) ^ (u + 1) := by
    intro u _
    let f : ι → ι → ℝ := fun l j ↦
      (p.weights l : ℝ) ^ (n - 1 - u) * (p.weights j : ℝ) * (1 - (p.weights l : ℝ)) ^ u
    have hsplit := sum_add_sum_offDiag f
    have hfull : (∑ l : ι, ∑ j : ι, f l j) =
        ∑ l : ι, (p.weights l : ℝ) ^ (n - 1 - u) * (1 - (p.weights l : ℝ)) ^ u := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hfac : (∑ j : ι, f l j) =
          ((p.weights l : ℝ) ^ (n - 1 - u) * (1 - (p.weights l : ℝ)) ^ u) *
            ∑ j : ι, (p.weights j : ℝ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [f]; ring
      rw [hfac, sum_coe_weights_simplex p, mul_one]
    have hoff_eq : (∑ x ∈ (Finset.univ : Finset ι).offDiag, f x.1 x.2) =
        (∑ l : ι, (p.weights l : ℝ) ^ (n - 1 - u) * (1 - (p.weights l : ℝ)) ^ u) -
          ∑ l : ι, f l l := by
      linarith
    change (∑ x ∈ (Finset.univ : Finset ι).offDiag, f x.1 x.2) = _
    rw [hoff_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    dsimp only [f]
    rw [pow_succ']
    ring
  have hoff_outer :
      (∑ u ∈ Finset.range (n - 2),
        (((n - 1 : ℕ) : ℝ) / (n : ℝ)) * ((n - 2).choose u : ℝ) *
          Real.log ((n - 1 - u : ℕ) : ℝ) ^ 2 *
          ∑ x ∈ (Finset.univ : Finset ι).offDiag,
            (p.weights x.1 : ℝ) ^ (n - 1 - u) * (p.weights x.2 : ℝ) *
              (1 - (p.weights x.1 : ℝ)) ^ u) =
      ∑ u ∈ Finset.range (n - 2),
        (((n - 1 : ℕ) : ℝ) / (n : ℝ)) * ((n - 2).choose u : ℝ) *
          Real.log ((n - 1 - u : ℕ) : ℝ) ^ 2 *
          ∑ l : ι, (p.weights l : ℝ) ^ (n - 1 - u) * (1 - (p.weights l : ℝ)) ^ (u + 1) :=
    Finset.sum_congr rfl fun u hu ↦ congrArg _ (hoff_collapse u hu)
  rw [hoff_outer]
  have hIcc_m :
      (∑ u ∈ Finset.range (n - 2),
        (((n - 1 : ℕ) : ℝ) / (n : ℝ)) * ((n - 2).choose u : ℝ) *
          Real.log ((n - 1 - u : ℕ) : ℝ) ^ 2 *
          ∑ l : ι, (p.weights l : ℝ) ^ (n - 1 - u) * (1 - (p.weights l : ℝ)) ^ (u + 1)) =
      ∑ m ∈ Finset.Icc 2 (n - 1),
        (((n - 1 : ℕ) : ℝ) / (n : ℝ)) * ((n - 2).choose (m - 1) : ℝ) *
          (∑ l : ι, (p.weights l : ℝ) ^ m * (1 - (p.weights l : ℝ)) ^ (n - m)) *
          Real.log (m : ℝ) ^ 2 := by
    refine Finset.sum_bij' (fun u _ ↦ n - 1 - u) (fun m _ ↦ n - 1 - m)
      (fun u hu ↦ ?_) (fun m hm ↦ ?_) (fun u hu ↦ ?_) (fun m hm ↦ ?_) (fun u hu ↦ ?_)
    · rw [Finset.mem_range] at hu
      rw [Finset.mem_Icc]
      omega
    · rw [Finset.mem_Icc] at hm
      rw [Finset.mem_range]
      omega
    · rw [Finset.mem_range] at hu
      omega
    · rw [Finset.mem_Icc] at hm
      omega
    · rw [Finset.mem_range] at hu
      have hsym : (n - 2).choose u = (n - 2).choose (n - 1 - u - 1) := by
        rw [show n - 1 - u - 1 = n - 2 - u by omega]
        exact (Nat.choose_symm (by omega)).symm
      have hu1 : u + 1 = n - (n - 1 - u) := by omega
      rw [hsym, hu1]
      ring
  rw [hIcc_m]
  have hsub_m : Finset.Icc 2 (n - 1) ⊆ Finset.Icc 2 n := by
    intro m hm
    rw [Finset.mem_Icc] at hm ⊢
    omega
  rw [← Finset.sum_subset hsub_m]
  intro m hm2n hmNot
  rw [Finset.mem_Icc] at hm2n hmNot
  have hmn : m = n := by omega
  subst hmn
  rw [Nat.choose_eq_zero_of_lt (by omega)]
  simp

private lemma double_sum_log_ratio_sq (m : ℕ) (c : ℕ → ℝ)
    (hc : ∑ a ∈ Finset.range (m + 1), c a = 1) :
    (∑ a ∈ Finset.range (m + 1), c a * Real.log ((m + 1 - a : ℕ) : ℝ) ^ 2) -
        (∑ a ∈ Finset.range m, c a * Real.log ((m + 1 - a : ℕ) : ℝ)) ^ 2 =
      ∑ a ∈ Finset.range m, c a *
        ∑ b ∈ Finset.Icc (a + 1) m, c b *
          Real.log (((m + 1 - a : ℕ) : ℝ) / ((m + 1 - b : ℕ) : ℝ)) ^ 2 := by
  let D : ℕ → ℝ := fun a ↦ Real.log ((m + 1 - a : ℕ) : ℝ)
  have hDlog : ∀ a b : ℕ, a ≤ m → b ≤ m →
      Real.log (((m + 1 - a : ℕ) : ℝ) / ((m + 1 - b : ℕ) : ℝ)) = D a - D b := by
    intro a b ha hb
    have ha_pos : (0 : ℝ) < ((m + 1 - a : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hb_pos : (0 : ℝ) < ((m + 1 - b : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    exact Real.log_div ha_pos.ne' hb_pos.ne'
  have hfull_sq :
      (∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1),
        c a * c b * (D a - D b) ^ 2) =
      2 * ((∑ a ∈ Finset.range (m + 1), c a * D a ^ 2) -
        (∑ a ∈ Finset.range (m + 1), c a * D a) ^ 2) := by
    have hexp : ∀ a b : ℕ,
        c a * c b * (D a - D b) ^ 2 =
          c b * (c a * D a ^ 2) + c a * (c b * D b ^ 2) - 2 * ((c a * D a) * (c b * D b)) :=
      fun _ _ ↦ by ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hc, one_mul, sq]
    ring
  have hdiag_0 :
      (∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1),
        c a * c b * (D a - D b) ^ 2) =
      2 * ∑ a ∈ Finset.range m, c a *
        ∑ b ∈ Finset.Icc (a + 1) m, c b * (D a - D b) ^ 2 := by
    have hsplit_b : ∀ a ∈ Finset.range (m + 1),
        (∑ b ∈ Finset.range (m + 1), c a * c b * (D a - D b) ^ 2) =
          (∑ b ∈ Finset.range a, c a * c b * (D a - D b) ^ 2) +
            c a * c a * (D a - D a) ^ 2 +
            ∑ b ∈ Finset.Icc (a + 1) m, c a * c b * (D a - D b) ^ 2 := by
      intro a ha
      rw [Finset.mem_range] at ha
      have h1 : Finset.range (m + 1) = Finset.range (a + 1) ∪ Finset.Icc (a + 1) m := by
        ext b
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
        omega
      have hd1 : Disjoint (Finset.range (a + 1)) (Finset.Icc (a + 1) m) := by
        rw [Finset.disjoint_left]
        intro b hb1 hb2
        rw [Finset.mem_range] at hb1
        rw [Finset.mem_Icc] at hb2
        omega
      rw [h1, Finset.sum_union hd1, Finset.sum_range_succ]
    rw [Finset.sum_congr rfl hsplit_b]
    simp only [sub_self, zero_pow two_ne_zero, mul_zero, add_zero, Finset.sum_add_distrib]
    have hlow_eq_high :
        (∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range a, c a * c b * (D a - D b) ^ 2) =
          ∑ a ∈ Finset.range (m + 1),
            ∑ b ∈ Finset.Icc (a + 1) m, c a * c b * (D a - D b) ^ 2 := by
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij'
        (fun p _ ↦ ⟨p.2, p.1⟩) (fun p _ ↦ ⟨p.2, p.1⟩)
        (fun p hp ↦ ?_) (fun p hp ↦ ?_) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun p _ ↦ ?_)
      · rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hp
        rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc]
        dsimp only
        omega
      · rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hp
        rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range]
        dsimp only
        omega
      · ring
    rw [hlow_eq_high, ← two_mul]
    congr 1
    rw [Finset.sum_range_succ (fun a ↦
      ∑ b ∈ Finset.Icc (a + 1) m, c a * c b * (D a - D b) ^ 2) m]
    have hIcc_empty : Finset.Icc (m + 1) m = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hIcc_empty, Finset.sum_empty, add_zero]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ by ring
  have hlog_sub :
      ∑ a ∈ Finset.range m, c a *
          ∑ b ∈ Finset.Icc (a + 1) m, c b *
            Real.log (((m + 1 - a : ℕ) : ℝ) / ((m + 1 - b : ℕ) : ℝ)) ^ 2 =
        ∑ a ∈ Finset.range m, c a *
          ∑ b ∈ Finset.Icc (a + 1) m, c b * (D a - D b) ^ 2 := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [Finset.mem_range] at ha
    congr 1
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    rw [Finset.mem_Icc] at hb
    rw [hDlog a b (by omega) hb.2]
  have htop : c m * D m = 0 := by
    dsimp only [D]
    have h1 : m + 1 - m = 1 := by omega
    rw [h1]
    simp
  have hrange_eq : (∑ a ∈ Finset.range (m + 1), c a * D a) = ∑ a ∈ Finset.range m, c a * D a := by
    rw [Finset.sum_range_succ, htop, add_zero]
  change (∑ a ∈ Finset.range (m + 1), c a * D a ^ 2) - (∑ a ∈ Finset.range m, c a * D a) ^ 2 = _
  rw [← hrange_eq]
  linarith [hfull_sq, hdiag_0, hlog_sub]

/-- Exact finite-sample variance identity for empirical Shannon entropy under
`multinomialMeasure n p`: `Var[H(p̂); multinomialMeasure n p] = exactEntropyVar n p` for every
`n : ℕ`. -/
theorem variance_finiteShannonEntropy_multinomialFreq [Fintype ι]
    (n : ℕ) (p : Convexity.StdSimplex ℝ≥0 ι) :
    ProbabilityTheory.variance
        (fun k : ι → ℕ ↦ InformationTheory.finiteShannonEntropy (multinomialFreq n k))
        (multinomialMeasure n p) =
      exactEntropyVar n p := by
  classical
  let μ := multinomialMeasure n p
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_multinomialMeasure n p
  have hsum_meas : MeasurableSet {k : ι → ℕ | ∑ l : ι, k l = n} :=
    (measurable_of_countable _) (measurableSet_singleton n)
  have hae_sum : ∀ᵐ k ∂μ, ∑ l : ι, k l = n := by
    change μ {k : ι → ℕ | ∑ l : ι, k l = n}ᶜ = 0
    rw [prob_compl_eq_zero_iff hsum_meas]
    exact multinomialMeasure_sum_eq n p
  rw [ProbabilityTheory.variance_eq_integral (measurable_of_countable _).aemeasurable]
  rcases le_or_gt n 1 with hn1 | hn2
  · have hae0 : (fun k : ι → ℕ ↦ InformationTheory.finiteShannonEntropy (multinomialFreq n k)) =ᵐ[μ]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [hae_sum] with k hk
      rw [finiteShannonEntropy_multinomialFreq_eq hk]
      have hlogn : Real.log n = 0 := by interval_cases n <;> simp
      have hterm0 : ∀ l : ι, (k l : ℝ) * Real.log (k l : ℝ) = 0 := by
        intro l
        have hkle : k l ≤ n :=
          (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ l)).trans hk.le
        have hkl1 : k l ≤ 1 := hkle.trans hn1
        interval_cases hkl : k l <;> simp
      simp [hlogn, hterm0]
    have hint0 : ∫ k : ι → ℕ,
        InformationTheory.finiteShannonEntropy (multinomialFreq n k) ∂μ = 0 := by
      rw [integral_congr_ae hae0, integral_zero]
    change ∫ ω : ι → ℕ,
        (InformationTheory.finiteShannonEntropy (multinomialFreq n ω) -
          ∫ x : ι → ℕ, InformationTheory.finiteShannonEntropy (multinomialFreq n x) ∂μ) ^ 2 ∂μ =
      exactEntropyVar n p
    rw [hint0]
    have hae0_sq :
        (fun k : ι → ℕ ↦
          (InformationTheory.finiteShannonEntropy (multinomialFreq n k) - 0) ^ 2) =ᵐ[μ]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [hae0] with k hk
      simp [hk]
    rw [integral_congr_ae hae0_sq, integral_zero]
    interval_cases n
    · exact (exactEntropyVar_zero p).symm
    · exact (exactEntropyVar_one p).symm
  · have hn_pos : 0 < n := by omega
    have hnR_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    let G : (ι → ℕ) → ℝ := fun k ↦ ∑ l : ι, (k l : ℝ) * Real.log (k l : ℝ)
    have hae_H :
        (fun k : ι → ℕ ↦ InformationTheory.finiteShannonEntropy (multinomialFreq n k)) =ᵐ[μ]
          fun k ↦ Real.log n - (n : ℝ)⁻¹ * G k := by
      filter_upwards [hae_sum] with k hk
      exact finiteShannonEntropy_multinomialFreq_eq hk
    have hint_eq :
        ∫ k : ι → ℕ, InformationTheory.finiteShannonEntropy (multinomialFreq n k) ∂μ =
          Real.log n - (n : ℝ)⁻¹ * ∫ k, G k ∂μ := by
      rw [integral_congr_ae hae_H]
      dsimp only [μ]
      rw [integral_sub (integrable_const _)
        ((integrable_multinomialMeasure G n p).const_mul _), integral_const, integral_const_mul]
      simp [Measure.real]
    have hvar_expand :
        (∫ k : ι → ℕ,
          (InformationTheory.finiteShannonEntropy (multinomialFreq n k) -
            ∫ x : ι → ℕ, InformationTheory.finiteShannonEntropy (multinomialFreq n x) ∂μ) ^ 2 ∂μ) =
          (n : ℝ)⁻¹ ^ 2 * ∫ k, G k ^ 2 ∂μ - ((n : ℝ)⁻¹ * ∫ k, G k ∂μ) ^ 2 := by
      have hae_sq :
          (fun k : ι → ℕ ↦
            (InformationTheory.finiteShannonEntropy (multinomialFreq n k) -
              ∫ x : ι → ℕ,
                InformationTheory.finiteShannonEntropy (multinomialFreq n x) ∂μ) ^ 2) =ᵐ[μ]
          fun k ↦ (n : ℝ)⁻¹ ^ 2 * G k ^ 2 -
            2 * ((n : ℝ)⁻¹ * ∫ x, G x ∂μ) * ((n : ℝ)⁻¹ * G k) +
            ((n : ℝ)⁻¹ * ∫ x, G x ∂μ) ^ 2 := by
        filter_upwards [hae_H] with k hk
        rw [hk, hint_eq]
        ring
      have hint1 : Integrable (fun k ↦ (n : ℝ)⁻¹ ^ 2 * G k ^ 2) μ :=
        (integrable_multinomialMeasure (fun k ↦ G k ^ 2) n p).const_mul _
      have hint2 : Integrable (fun k ↦ 2 * ((n : ℝ)⁻¹ * ∫ x, G x ∂μ) * ((n : ℝ)⁻¹ * G k)) μ :=
        ((integrable_multinomialMeasure G n p).const_mul _).const_mul _
      have hadd_int :
          (∫ k : ι → ℕ,
            ((n : ℝ)⁻¹ ^ 2 * G k ^ 2 -
              2 * ((n : ℝ)⁻¹ * ∫ x, G x ∂μ) * ((n : ℝ)⁻¹ * G k) +
              ((n : ℝ)⁻¹ * ∫ x, G x ∂μ) ^ 2) ∂μ) =
          (∫ k : ι → ℕ,
            ((n : ℝ)⁻¹ ^ 2 * G k ^ 2 -
              2 * ((n : ℝ)⁻¹ * ∫ x, G x ∂μ) * ((n : ℝ)⁻¹ * G k)) ∂μ) +
            ∫ _ : ι → ℕ, ((n : ℝ)⁻¹ * ∫ x, G x ∂μ) ^ 2 ∂μ :=
        integral_add (hint1.sub hint2) (integrable_const _)
      have hsub_int :
          (∫ k : ι → ℕ,
            ((n : ℝ)⁻¹ ^ 2 * G k ^ 2 -
              2 * ((n : ℝ)⁻¹ * ∫ x, G x ∂μ) * ((n : ℝ)⁻¹ * G k)) ∂μ) =
          (∫ k : ι → ℕ, (n : ℝ)⁻¹ ^ 2 * G k ^ 2 ∂μ) -
            ∫ k : ι → ℕ, 2 * ((n : ℝ)⁻¹ * ∫ x, G x ∂μ) * ((n : ℝ)⁻¹ * G k) ∂μ :=
        integral_sub hint1 hint2
      rw [integral_congr_ae hae_sq, hadd_int, hsub_int,
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const]
      simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul]
      ring
    change (∫ k : ι → ℕ,
        (InformationTheory.finiteShannonEntropy (multinomialFreq n k) -
          ∫ x : ι → ℕ, InformationTheory.finiteShannonEntropy (multinomialFreq n x) ∂μ) ^ 2 ∂μ) =
      exactEntropyVar n p
    rw [hvar_expand]
    have hGsq_exp :
        (n : ℝ)⁻¹ ^ 2 * ∫ k, G k ^ 2 ∂μ =
          (∑ l : ι, (n : ℝ)⁻¹ ^ 2 *
            ∫ k : ι → ℕ, ((k l : ℝ) * Real.log (k l : ℝ)) ^ 2 ∂μ) +
          ∑ x ∈ (Finset.univ : Finset ι).offDiag,
            (n : ℝ)⁻¹ ^ 2 *
              ∫ k : ι → ℕ,
                ((k x.1 : ℝ) * Real.log (k x.1 : ℝ)) *
                  ((k x.2 : ℝ) * Real.log (k x.2 : ℝ)) ∂μ := by
      have hGsq_pt : ∀ k : ι → ℕ,
          (n : ℝ)⁻¹ ^ 2 * G k ^ 2 =
            (∑ l : ι, (n : ℝ)⁻¹ ^ 2 * ((k l : ℝ) * Real.log (k l : ℝ)) ^ 2) +
            ∑ x ∈ (Finset.univ : Finset ι).offDiag,
              (n : ℝ)⁻¹ ^ 2 *
                (((k x.1 : ℝ) * Real.log (k x.1 : ℝ)) * ((k x.2 : ℝ) * Real.log (k x.2 : ℝ))) := by
        intro k
        dsimp only [G]
        rw [sq (∑ l : ι, (k l : ℝ) * Real.log (k l : ℝ)), Fintype.sum_mul_sum,
          ← sum_add_sum_offDiag (fun l j ↦
            ((k l : ℝ) * Real.log (k l : ℝ)) * ((k j : ℝ) * Real.log (k j : ℝ))),
          mul_add, Finset.mul_sum, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        ring
      rw [← integral_const_mul]
      simp_rw [hGsq_pt]
      dsimp only [μ]
      rw [integral_add
        (integrable_finsetSum _ fun _ _ ↦ (integrable_multinomialMeasure _ n p).const_mul _)
        (integrable_finsetSum _ fun _ _ ↦ (integrable_multinomialMeasure _ n p).const_mul _),
        integral_finsetSum _ fun _ _ ↦ (integrable_multinomialMeasure _ n p).const_mul _,
        integral_finsetSum _ fun _ _ ↦ (integrable_multinomialMeasure _ n p).const_mul _]
      simp_rw [integral_const_mul]
    rw [hGsq_exp]
    have hdiag_sum :
        (∑ l : ι, (n : ℝ)⁻¹ ^ 2 *
          ∫ k : ι → ℕ, ((k l : ℝ) * Real.log (k l : ℝ)) ^ 2 ∂μ) =
        ∑ m ∈ Finset.Icc 2 n,
          (((m : ℝ) / (n : ℝ)) * ((n - 1).choose (m - 1) : ℝ) *
            (∑ l : ι, (p.weights l : ℝ) ^ m * (1 - (p.weights l : ℝ)) ^ (n - m)) *
            Real.log (m : ℝ) ^ 2) := by
      have hdiag_l :
          (∑ l : ι, (n : ℝ)⁻¹ ^ 2 *
            ∫ k : ι → ℕ, ((k l : ℝ) * Real.log (k l : ℝ)) ^ 2 ∂μ) =
          ∑ l : ι, ∑ m ∈ Finset.Icc 2 n,
            ((m : ℝ) / (n : ℝ)) * ((n - 1).choose (m - 1) : ℝ) *
              (p.weights l : ℝ) ^ m * (1 - (p.weights l : ℝ)) ^ (n - m) *
              Real.log (m : ℝ) ^ 2 :=
        Finset.sum_congr rfl fun l _ ↦ integral_sq_diag_multinomialMeasure n hn2 p l
      rw [hdiag_l, Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hfactor : ∀ x : ι,
          ((m : ℝ) / (n : ℝ)) * ((n - 1).choose (m - 1) : ℝ) *
              (p.weights x : ℝ) ^ m * (1 - (p.weights x : ℝ)) ^ (n - m) *
              Real.log (m : ℝ) ^ 2 =
            (((m : ℝ) / (n : ℝ)) * ((n - 1).choose (m - 1) : ℝ) * Real.log (m : ℝ) ^ 2) *
              ((p.weights x : ℝ) ^ m * (1 - (p.weights x : ℝ)) ^ (n - m)) := fun _ ↦ by ring
      rw [Finset.sum_congr rfl fun x _ ↦ hfactor x, ← Finset.mul_sum]
      ring
    rw [hdiag_sum, offDiag_trinomial_log_decomp n hn2 p]
    have hmerge :
        (∑ m ∈ Finset.Icc 2 n,
            (((m : ℝ) / (n : ℝ)) * ((n - 1).choose (m - 1) : ℝ) *
              (∑ l : ι, (p.weights l : ℝ) ^ m * (1 - (p.weights l : ℝ)) ^ (n - m)) *
              Real.log (m : ℝ) ^ 2)) +
          (∑ m ∈ Finset.Icc 2 n,
            (((n - 1 : ℕ) : ℝ) / (n : ℝ)) * ((n - 2).choose (m - 1) : ℝ) *
              (∑ l : ι, (p.weights l : ℝ) ^ m * (1 - (p.weights l : ℝ)) ^ (n - m)) *
              Real.log (m : ℝ) ^ 2) =
        ∑ m ∈ Finset.Icc 2 n,
          ((n - 1).choose (m - 1) : ℝ) *
            (∑ l : ι, (p.weights l : ℝ) ^ m * (1 - (p.weights l : ℝ)) ^ (n - m)) *
            Real.log (m : ℝ) ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_Icc] at hm
      rcases eq_or_lt_of_le hm.2 with hmn_eq | hmn
      · rw [hmn_eq]
        have hzero : (n - 2).choose (n - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        rw [hzero, Nat.cast_zero, mul_zero, zero_mul, zero_mul, add_zero, div_self hnR_pos.ne',
          one_mul]
      · have hm1 : 1 ≤ m := le_trans (by decide) hm.1
        have hpascal := mul_choose_add_mul_choose_eq n m hm1 hmn
        have hpascalR :
            (m : ℝ) * ((n - 1).choose (m - 1) : ℝ) +
                ((n - 1 : ℕ) : ℝ) * ((n - 2).choose (m - 1) : ℝ) =
              (n : ℝ) * ((n - 1).choose (m - 1) : ℝ) := by
          exact_mod_cast hpascal
        calc
          ((m : ℝ) / (n : ℝ)) * ((n - 1).choose (m - 1) : ℝ) *
              (∑ l : ι, (p.weights l : ℝ) ^ m * (1 - (p.weights l : ℝ)) ^ (n - m)) *
              Real.log (m : ℝ) ^ 2 +
            (((n - 1 : ℕ) : ℝ) / (n : ℝ)) * ((n - 2).choose (m - 1) : ℝ) *
              (∑ l : ι, (p.weights l : ℝ) ^ m * (1 - (p.weights l : ℝ)) ^ (n - m)) *
              Real.log (m : ℝ) ^ 2
              = ((n : ℝ)⁻¹ *
                  ((m : ℝ) * ((n - 1).choose (m - 1) : ℝ) +
                    ((n - 1 : ℕ) : ℝ) * ((n - 2).choose (m - 1) : ℝ))) *
                  (∑ l : ι, (p.weights l : ℝ) ^ m * (1 - (p.weights l : ℝ)) ^ (n - m)) *
                  Real.log (m : ℝ) ^ 2 := by ring
          _ = ((n : ℝ)⁻¹ * ((n : ℝ) * ((n - 1).choose (m - 1) : ℝ))) *
                  (∑ l : ι, (p.weights l : ℝ) ^ m * (1 - (p.weights l : ℝ)) ^ (n - m)) *
                  Real.log (m : ℝ) ^ 2 := by rw [hpascalR]
          _ = ((n - 1).choose (m - 1) : ℝ) *
                  (∑ l : ι, (p.weights l : ℝ) ^ m * (1 - (p.weights l : ℝ)) ^ (n - m)) *
                  Real.log (m : ℝ) ^ 2 := by
                rw [← mul_assoc, inv_mul_cancel₀ hnR_pos.ne', one_mul]
    rw [← add_sub_assoc, hmerge]
    have hmean_G :
        (n : ℝ)⁻¹ * ∫ k, G k ∂μ =
          Real.log n - exactEntropyMean n p := by
      have hH_eq := integral_finiteShannonEntropy_multinomialFreq n p
      linarith [hint_eq, hH_eq]
    have hmean_sum :
        Real.log n - exactEntropyMean n p =
          ∑ a ∈ Finset.range (n - 1),
            ((n - 1).choose a : ℝ) *
              (∑ l : ι, (p.weights l : ℝ) ^ (n - a) * (1 - (p.weights l : ℝ)) ^ a) *
              Real.log ((n - a : ℕ) : ℝ) := by
      rw [exactEntropyMean_def, sub_sub_cancel]
      refine Finset.sum_bij' (fun j _ ↦ j - 1) (fun a _ ↦ a + 1)
        (fun j hj ↦ ?_) (fun a ha ↦ ?_) (fun j hj ↦ ?_) (fun a ha ↦ ?_) (fun j hj ↦ ?_)
      · rw [Finset.mem_Icc] at hj
        rw [Finset.mem_range]
        omega
      · rw [Finset.mem_range] at ha
        rw [Finset.mem_Icc]
        omega
      · rw [Finset.mem_Icc] at hj
        omega
      · rw [Finset.mem_range] at ha
        omega
      · rw [Finset.mem_Icc] at hj
        have h1 : n - j = n - 1 - (j - 1) := by omega
        have h2 : n - j + 1 = n - (j - 1) := by omega
        have hsym : (n - 1).choose (n - 1 - (j - 1)) = (n - 1).choose (j - 1) :=
          Nat.choose_symm (by omega)
        rw [h2, h1, hsym]
        ring
    have hsecond_sum :
        (∑ m ∈ Finset.Icc 2 n,
          ((n - 1).choose (m - 1) : ℝ) *
            (∑ l : ι, (p.weights l : ℝ) ^ m * (1 - (p.weights l : ℝ)) ^ (n - m)) *
            Real.log (m : ℝ) ^ 2) =
        ∑ a ∈ Finset.range n,
          ((n - 1).choose a : ℝ) *
            (∑ l : ι, (p.weights l : ℝ) ^ (n - a) * (1 - (p.weights l : ℝ)) ^ a) *
            Real.log ((n - a : ℕ) : ℝ) ^ 2 := by
      have hn_succ : n = (n - 1) + 1 := by omega
      conv_rhs => congr; rw [hn_succ]
      rw [Finset.sum_range_succ]
      have htop0 :
          ((n - 1).choose (n - 1) : ℝ) *
              (∑ l : ι, (p.weights l : ℝ) ^ (n - (n - 1)) * (1 - (p.weights l : ℝ)) ^ (n - 1)) *
              Real.log ((n - (n - 1) : ℕ) : ℝ) ^ 2 = 0 := by
        have h1 : n - (n - 1) = 1 := by omega
        rw [h1]
        simp
      rw [htop0, add_zero]
      refine Finset.sum_bij' (fun m _ ↦ n - m) (fun a _ ↦ n - a)
        (fun m hm ↦ ?_) (fun a ha ↦ ?_) (fun m hm ↦ ?_) (fun a ha ↦ ?_) (fun m hm ↦ ?_)
      · rw [Finset.mem_Icc] at hm
        rw [Finset.mem_range]
        omega
      · rw [Finset.mem_range] at ha
        rw [Finset.mem_Icc]
        omega
      · rw [Finset.mem_Icc] at hm
        omega
      · rw [Finset.mem_range] at ha
        omega
      · rw [Finset.mem_Icc] at hm
        have hsym : (n - 1).choose (m - 1) = (n - 1).choose (n - m) := by
          rw [show n - m = (n - 1) - (m - 1) by omega]
          exact (Nat.choose_symm (by omega)).symm
        have hsub : n - (n - m) = m := by omega
        rw [hsym, hsub]
    rw [hmean_G, hmean_sum, hsecond_sum]
    let c : ℕ → ℝ := fun a ↦
      ((n - 1).choose a : ℝ) *
        ∑ l : ι, (p.weights l : ℝ) ^ (n - a) * (1 - (p.weights l : ℝ)) ^ a
    have hc_sum : ∑ a ∈ Finset.range ((n - 1) + 1), c a = 1 := by
      rw [← sum_binom_simplex_eq_one (n - 1) p]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      dsimp only [c]
      have ha : n - a = (n - 1) + 1 - a := by omega
      rw [ha]
    have hdbl := double_sum_log_ratio_sq (n - 1) c hc_sum
    have hnm1 : (n - 1) + 1 = n := by omega
    rw [hnm1] at hdbl
    simp_rw [c] at hdbl
    rw [exactEntropyVar_def n p, sub_right_comm, ← hdbl]

end ExactVariance

end Papers.arxiv_2209_07650

end
