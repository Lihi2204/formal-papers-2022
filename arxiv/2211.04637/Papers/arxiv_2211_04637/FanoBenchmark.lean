module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kein Yukiyoshi, Naoki Ishikawa, "Quantum
   Search Algorithm for Binary Constant Weight Codes", arXiv:2211.04637 (v1),
   https://arxiv.org/abs/2211.04637. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_04637.GroverUpperBound
public import Papers.arxiv_2211_04637.QuboFormulation
public import Papers.arxiv_2211_04637.SolutionBijection
public import Papers.arxiv_2211_04637.SolutionCountLowerBound

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `(7, 3, 4, 7)` Fano Benchmark and Joint Intended-Domain Non-Vacuity Witnesses

Formalization of the upper-triangular QUBO matrix representation, the $(7, 3, 4, 7)$ Fano-plane
benchmark example (Section III-E, eqs. `(60)`–`(63)`), and joint intended-domain non-vacuity
witnesses in Kein Yukiyoshi and Naoki Ishikawa,
*Quantum Search Algorithm for Binary Constant Weight Codes* (`arXiv:2211.04637v1`):

1. **Upper-triangular QUBO matrix representation (`quboMatrixFast`, `quboObjFast_eq_quadForm`)**:
   - Exact quadratic identity
     $E''(\mathbf{x}) = \mathbf{x}^{\mathrm{T}} \mathbf{Q}'' \mathbf{x} + \rho'' (M - 1)^2$.
2. **Concrete `(7, 3, 4, 7)` Fano-plane QUBO benchmark (Section III-E, eqs. `(60)`–`(63)`)**:
   - `Papers.arxiv_2211_04637.exampleReducedMatrix` ($\mathbf{P}'(7, 3)$),
     `Papers.arxiv_2211_04637.exampleQuboMatrix` ($\mathbf{Q}$),
     `Papers.arxiv_2211_04637.exampleOptVec` ($\mathbf{x}_{\mathrm{opt}}$), and
     `Papers.arxiv_2211_04637.exampleOptCode` ($\mathcal{C}_{\mathrm{opt}}$): verification of
     $q_1 = 22$, $l = 5$, $\overline{E}'_{\mathrm{min}} = 15$, $\rho'' = 16$,
     $\overline{E}''_{\mathrm{max}} = 11488$, $q_2'' = 15$, $q_2' = 22$, entrywise agreement
     with $\mathbf{P}'(7, 3)$ and $\mathbf{Q}$, global optimality $15 \le E''(\mathbf{x})$, and
     $E''(\mathbf{x}_{\mathrm{opt}}) = 15$.
3. **Joint intended-domain non-vacuity witnesses**:
   - `Papers.arxiv_2211_04637.theorem4_branch1_and_theorem5_witness`,
     `Papers.arxiv_2211_04637.theorem4_branch2_intended_domain_witness`, and
     `Papers.arxiv_2211_04637.fano_end_to_end_gas_witness`.

## Source correspondence

- `main.tex` (`arXiv:2211.04637v1`):
  - Section III-E (eqs. `(60)`–`(63)`): `quboMatrixFast`, `quboObjFast_eq_quadForm`,
    `exampleReducedMatrix`, `exampleQuboMatrix`, `exampleOptVec`, `exampleOptCode`,
    `example_quboMatrixFast_eq`, `example_quboObjFast_opt`, `example_quboObjFast_ge_fifteen`.

-/

public section

namespace Papers.arxiv_2211_04637

open Finset Matrix

/-! ### Section III-E: Upper-Triangular QUBO Matrix and `(7, 3, 4, 7)` Fano Benchmark -/

section SpecificExample

/-- Upper-triangular QUBO matrix $\mathbf{Q}'' \in \mathbb{R}^{q_1 \times q_1}$ for
`quboObjFast n w M d`: $Q''_{r, r} = \rho'' - 2\rho''(M - 1)$, $Q''_{r, c} = \langle \mathbf{p}'_r,
\mathbf{p}'_c \rangle^l + 2\rho''$ for $r < c$, and $0$ for $r > c$. -/
noncomputable def quboMatrixFast (n w M d : ℕ) :
    Matrix (Fin (reducedCombNumVars n w d)) (Fin (reducedCombNumVars n w d)) ℝ :=
  Matrix.of fun r c ↦
    if r = c then
      quboPenaltyCoeffFast w M d - 2 * quboPenaltyCoeffFast w M d * ((M - 1 : ℕ) : ℝ)
    else if r < c then
      (binaryDot (reducedCombRow n w d r) (reducedCombRow n w d c) : ℝ) ^ quboExp w M d +
        2 * quboPenaltyCoeffFast w M d
    else 0

lemma quboMatrixFast_def (n w M d : ℕ) :
    quboMatrixFast n w M d = Matrix.of fun r c : Fin (reducedCombNumVars n w d) ↦
      if r = c then
        quboPenaltyCoeffFast w M d - 2 * quboPenaltyCoeffFast w M d * ((M - 1 : ℕ) : ℝ)
      else if r < c then
        (binaryDot (reducedCombRow n w d r) (reducedCombRow n w d c) : ℝ) ^ quboExp w M d +
          2 * quboPenaltyCoeffFast w M d
      else 0 := by rfl

@[simp, grind =]
lemma quboMatrixFast_apply (n w M d : ℕ) (r c : Fin (reducedCombNumVars n w d)) :
    quboMatrixFast n w M d r c =
      if r = c then
        quboPenaltyCoeffFast w M d - 2 * quboPenaltyCoeffFast w M d * ((M - 1 : ℕ) : ℝ)
      else if r < c then
        (binaryDot (reducedCombRow n w d r) (reducedCombRow n w d c) : ℝ) ^ quboExp w M d +
          2 * quboPenaltyCoeffFast w M d
      else 0 := by rfl

private lemma zmod2_val_mul_self_real (a : ZMod 2) :
    ((a.val : ℕ) : ℝ) * ((a.val : ℕ) : ℝ) = ((a.val : ℕ) : ℝ) := by
  fin_cases a
  · change ((0 : ℕ) : ℝ) * ((0 : ℕ) : ℝ) = ((0 : ℕ) : ℝ); norm_num
  · change ((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) = ((1 : ℕ) : ℝ); norm_num

private lemma zmod2_val_eq_ite_fb (a : ZMod 2) : a.val = if a ≠ 0 then 1 else 0 := by
  revert a; decide

private lemma zmod2_eq_one_of_ne_zero_fb {a : ZMod 2} (ha : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact absurd rfl ha
  · rfl

private lemma sum_fin_split_lt {N : ℕ} (f : Fin N → ℝ) (r : Fin N) :
    (∑ c : Fin N, f c) =
      f r + (∑ c ∈ Finset.univ.filter (fun c ↦ r < c), f c) +
        (∑ c ∈ Finset.univ.filter (fun c ↦ c < r), f c) := by
  have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin N))
    (fun c ↦ r ≤ c) f
  have hle_split : (∑ c ∈ Finset.univ.filter (fun c ↦ r ≤ c), f c) =
      f r + (∑ c ∈ Finset.univ.filter (fun c ↦ r < c), f c) := by
    have hins : Finset.univ.filter (fun c : Fin N ↦ r ≤ c) =
        insert r (Finset.univ.filter (fun c : Fin N ↦ r < c)) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      omega
    rw [hins, Finset.sum_insert (by simp)]
  have hnot_eq : Finset.univ.filter (fun c : Fin N ↦ ¬ r ≤ c) =
      Finset.univ.filter (fun c : Fin N ↦ c < r) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
  rw [hle_split, hnot_eq] at hpart
  exact hpart.symm

private lemma sum_double_lt_swap {N : ℕ} (g : Fin N → Fin N → ℝ) :
    (∑ r : Fin N, ∑ c ∈ Finset.univ.filter (fun c ↦ c < r), g r c) =
      ∑ r : Fin N, ∑ c ∈ Finset.univ.filter (fun c ↦ r < c), g c r := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]

/-- **Quadratic-matrix representation of $E''(\mathbf{x})$**: for every binary vector
$\mathbf{x} \in \mathbb{F}_2^{q_1}$,
$E''(\mathbf{x}) = \mathbf{x}^{\mathrm{T}} \mathbf{Q}'' \mathbf{x} +
\rho'' (M - 1)^2$. -/
theorem quboObjFast_eq_quadForm (n w M d : ℕ)
    (x : Fin (reducedCombNumVars n w d) → ZMod 2) :
    quboObjFast n w M d x =
      dotProduct (fun r ↦ ((x r).val : ℝ))
        (quboMatrixFast n w M d *ᵥ (fun r ↦ ((x r).val : ℝ))) +
        quboPenaltyCoeffFast w M d * ((M - 1 : ℕ) : ℝ) ^ 2 := by
  let v : Fin (reducedCombNumVars n w d) → ℝ := fun r ↦ ((x r).val : ℝ)
  set ρ := quboPenaltyCoeffFast w M d
  set K : ℝ := ((M - 1 : ℕ) : ℝ)
  set S₁ : ℝ := ∑ r : Fin (reducedCombNumVars n w d), v r
  set S₂ : ℝ := ∑ r : Fin (reducedCombNumVars n w d),
    ∑ c ∈ Finset.univ.filter (fun c ↦ r < c), v r * v c
  have hsq_S₁ : S₁ ^ 2 = S₁ + 2 * S₂ := by
    have hmul : S₁ * S₁ =
        ∑ r : Fin (reducedCombNumVars n w d), ∑ c : Fin (reducedCombNumVars n w d), v r * v c := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.mul_sum Finset.univ v (v r)
    have hsplit : (∑ r : Fin (reducedCombNumVars n w d),
          ∑ c : Fin (reducedCombNumVars n w d), v r * v c) =
        (∑ r : Fin (reducedCombNumVars n w d), v r * v r) +
        (∑ r : Fin (reducedCombNumVars n w d),
          ∑ c ∈ Finset.univ.filter (fun c ↦ r < c), v r * v c) +
        (∑ r : Fin (reducedCombNumVars n w d),
          ∑ c ∈ Finset.univ.filter (fun c ↦ c < r), v r * v c) := by
      have h1 : ∀ r : Fin (reducedCombNumVars n w d),
          (∑ c : Fin (reducedCombNumVars n w d), v r * v c) =
          v r * v r + (∑ c ∈ Finset.univ.filter (fun c ↦ r < c), v r * v c) +
            (∑ c ∈ Finset.univ.filter (fun c ↦ c < r), v r * v c) :=
        fun r ↦ sum_fin_split_lt (fun c ↦ v r * v c) r
      simp_rw [h1, Finset.sum_add_distrib]
    have hdiag : (∑ r : Fin (reducedCombNumVars n w d), v r * v r) = S₁ :=
      Finset.sum_congr rfl fun r _ ↦ zmod2_val_mul_self_real (x r)
    have hlow : (∑ r : Fin (reducedCombNumVars n w d),
        ∑ c ∈ Finset.univ.filter (fun c ↦ c < r), v r * v c) = S₂ := by
      rw [sum_double_lt_swap]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ mul_comm (v c) (v r)
    rw [sq, hmul, hsplit, hdiag, hlow]
    dsimp only [S₂]
    ring
  have hquad : dotProduct v (quboMatrixFast n w M d *ᵥ v) =
      quboCostRed n w M d x + (ρ - 2 * ρ * K) * S₁ + 2 * ρ * S₂ := by
    have hmul_eq : dotProduct v (quboMatrixFast n w M d *ᵥ v) =
        ∑ r : Fin (reducedCombNumVars n w d),
          ∑ c : Fin (reducedCombNumVars n w d), v r * quboMatrixFast n w M d r c * v c := by
      rw [dotProduct]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      ring
    have hsplit_q : (∑ r : Fin (reducedCombNumVars n w d),
          ∑ c : Fin (reducedCombNumVars n w d), v r * quboMatrixFast n w M d r c * v c) =
        (∑ r : Fin (reducedCombNumVars n w d), v r * quboMatrixFast n w M d r r * v r) +
        (∑ r : Fin (reducedCombNumVars n w d), ∑ c ∈ Finset.univ.filter (fun c ↦ r < c),
          v r * quboMatrixFast n w M d r c * v c) +
        (∑ r : Fin (reducedCombNumVars n w d), ∑ c ∈ Finset.univ.filter (fun c ↦ c < r),
          v r * quboMatrixFast n w M d r c * v c) := by
      have h1 : ∀ r : Fin (reducedCombNumVars n w d),
          (∑ c : Fin (reducedCombNumVars n w d), v r * quboMatrixFast n w M d r c * v c) =
          v r * quboMatrixFast n w M d r r * v r +
          (∑ c ∈ Finset.univ.filter (fun c ↦ r < c), v r * quboMatrixFast n w M d r c * v c) +
          (∑ c ∈ Finset.univ.filter (fun c ↦ c < r), v r * quboMatrixFast n w M d r c * v c) :=
        fun r ↦ sum_fin_split_lt (fun c ↦ v r * quboMatrixFast n w M d r c * v c) r
      simp_rw [h1, Finset.sum_add_distrib]
    rw [hmul_eq, hsplit_q]
    have hdiag_q : (∑ r : Fin (reducedCombNumVars n w d),
          v r * quboMatrixFast n w M d r r * v r) =
        (ρ - 2 * ρ * K) * S₁ := by
      have hterm : ∀ r : Fin (reducedCombNumVars n w d),
          v r * quboMatrixFast n w M d r r * v r = (ρ - 2 * ρ * K) * v r := by
        intro r
        rw [quboMatrixFast_apply]
        simp only [↓reduceIte]
        have hvv := zmod2_val_mul_self_real (x r)
        calc v r * (ρ - 2 * ρ * K) * v r = (ρ - 2 * ρ * K) * (v r * v r) := by ring
          _ = (ρ - 2 * ρ * K) * v r := by rw [hvv]
      simp_rw [hterm]
      exact (Finset.mul_sum Finset.univ v (ρ - 2 * ρ * K)).symm
    have hup_q : (∑ r : Fin (reducedCombNumVars n w d),
          ∑ c ∈ Finset.univ.filter (fun c ↦ r < c),
          v r * quboMatrixFast n w M d r c * v c) =
        quboCostRed n w M d x + 2 * ρ * S₂ := by
      rw [quboCostRed_def]
      have hterm : ∀ r : Fin (reducedCombNumVars n w d),
          (∑ c ∈ Finset.univ.filter (fun c ↦ r < c),
            v r * quboMatrixFast n w M d r c * v c) =
          (∑ c ∈ Finset.univ.filter (fun c ↦ r < c),
            (binaryDot (reducedCombRow n w d r) (reducedCombRow n w d c) : ℝ) ^ quboExp w M d *
              v r * v c) +
          2 * ρ * (∑ c ∈ Finset.univ.filter (fun c ↦ r < c), v r * v c) := by
        intro r
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c hc ↦ ?_
        have hrc : r < c := (Finset.mem_filter.mp hc).2
        have hne : r ≠ c := ne_of_lt hrc
        rw [quboMatrixFast_apply]
        simp only [hne, ↓reduceIte, hrc]
        ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hlow_q : (∑ r : Fin (reducedCombNumVars n w d),
          ∑ c ∈ Finset.univ.filter (fun c ↦ c < r),
          v r * quboMatrixFast n w M d r c * v c) = 0 := by
      refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun c hc ↦ ?_
      have hcr : c < r := (Finset.mem_filter.mp hc).2
      rw [quboMatrixFast_apply]
      split_ifs <;> [omega; omega; ring]
    rw [hdiag_q, hup_q, hlow_q, add_zero]
    ring
  rw [quboObjFast_def, quboPenaltyRed_def]
  have hS₁_eq : ((∑ r : Fin (reducedCombNumVars n w d), (x r).val : ℕ) : ℝ) = S₁ := by
    push_cast
    rfl
  rw [hS₁_eq]
  change quboCostRed n w M d x + ρ * (S₁ - K) ^ 2 =
    dotProduct v (quboMatrixFast n w M d *ᵥ v) + ρ * K ^ 2
  rw [hquad]
  have hpen_exp : (S₁ - K) ^ 2 = S₁ ^ 2 - 2 * K * S₁ + K ^ 2 := by ring
  rw [hpen_exp, hsq_S₁]
  ring

/-- Row lookup helper for `exampleReducedMatrix`. -/
def exampleRedRowFun : ℕ → Fin 7 → ZMod 2
  | 0 => ![1, 0, 0, 1, 1, 0, 0]
  | 1 => ![1, 0, 0, 1, 0, 1, 0]
  | 2 => ![1, 0, 0, 1, 0, 0, 1]
  | 3 => ![1, 0, 0, 0, 1, 1, 0]
  | 4 => ![1, 0, 0, 0, 1, 0, 1]
  | 5 => ![1, 0, 0, 0, 0, 1, 1]
  | 6 => ![0, 1, 0, 1, 1, 0, 0]
  | 7 => ![0, 1, 0, 1, 0, 1, 0]
  | 8 => ![0, 1, 0, 1, 0, 0, 1]
  | 9 => ![0, 1, 0, 0, 1, 1, 0]
  | 10 => ![0, 1, 0, 0, 1, 0, 1]
  | 11 => ![0, 1, 0, 0, 0, 1, 1]
  | 12 => ![0, 0, 1, 1, 1, 0, 0]
  | 13 => ![0, 0, 1, 1, 0, 1, 0]
  | 14 => ![0, 0, 1, 1, 0, 0, 1]
  | 15 => ![0, 0, 1, 0, 1, 1, 0]
  | 16 => ![0, 0, 1, 0, 1, 0, 1]
  | 17 => ![0, 0, 1, 0, 0, 1, 1]
  | 18 => ![0, 0, 0, 1, 1, 1, 0]
  | 19 => ![0, 0, 0, 1, 1, 0, 1]
  | 20 => ![0, 0, 0, 1, 0, 1, 1]
  | 21 => ![0, 0, 0, 0, 1, 1, 1]
  | _ => 0

/-- Explicit reduced combinatorial matrix $\mathbf{P}'(7, 3) \in \mathbb{F}_2^{22 \times 7}$. -/
def exampleReducedMatrix : Matrix (Fin 22) (Fin 7) (ZMod 2) :=
  Matrix.of fun r c ↦ exampleRedRowFun r.val c

/-- Row lookup helper for `exampleQuboMatrix`. -/
def exampleQuboRowFun : ℕ → Fin 22 → ℤ
  | 0 => ![-176, 64, 64, 64, 64, 33, 64, 33, 33, 33, 33,
      32, 64, 33, 33, 33, 33, 32, 64, 64, 33, 33]
  | 1 => ![0, -176, 64, 64, 33, 64, 33, 64, 33, 33, 32,
      33, 33, 64, 33, 33, 32, 33, 64, 33, 64, 33]
  | 2 => ![0, 0, -176, 33, 64, 64, 33, 33, 64, 32, 33,
      33, 33, 33, 64, 32, 33, 33, 33, 64, 64, 33]
  | 3 => ![0, 0, 0, -176, 64, 64, 33, 33, 32, 64, 33,
      33, 33, 33, 32, 64, 33, 33, 64, 33, 33, 64]
  | 4 => ![0, 0, 0, 0, -176, 64, 33, 32, 33, 33, 64,
      33, 33, 32, 33, 33, 64, 33, 33, 64, 33, 64]
  | 5 => ![0, 0, 0, 0, 0, -176, 32, 33, 33, 33, 33,
      64, 32, 33, 33, 33, 33, 64, 33, 33, 64, 64]
  | 6 => ![0, 0, 0, 0, 0, 0, -176, 64, 64, 64, 64,
      33, 64, 33, 33, 33, 33, 32, 64, 64, 33, 33]
  | 7 => ![0, 0, 0, 0, 0, 0, 0, -176, 64, 64, 33,
      64, 33, 64, 33, 33, 32, 33, 64, 33, 64, 33]
  | 8 => ![0, 0, 0, 0, 0, 0, 0, 0, -176, 33, 64,
      64, 33, 33, 64, 32, 33, 33, 33, 64, 64, 33]
  | 9 => ![0, 0, 0, 0, 0, 0, 0, 0, 0, -176, 64,
      64, 33, 33, 32, 64, 33, 33, 64, 33, 33, 64]
  | 10 => ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -176,
      64, 33, 32, 33, 33, 64, 33, 33, 64, 33, 64]
  | 11 => ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      -176, 32, 33, 33, 33, 33, 64, 33, 33, 64, 64]
  | 12 => ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, -176, 64, 64, 64, 64, 33, 64, 64, 33, 33]
  | 13 => ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, -176, 64, 64, 33, 64, 64, 33, 64, 33]
  | 14 => ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, -176, 33, 64, 64, 33, 64, 64, 33]
  | 15 => ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, -176, 64, 64, 64, 33, 33, 64]
  | 16 => ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, -176, 64, 33, 64, 33, 64]
  | 17 => ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, -176, 33, 33, 64, 64]
  | 18 => ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, -176, 64, 64, 64]
  | 19 => ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, -176, 64, 64]
  | 20 => ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, -176, 64]
  | 21 => ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -176]
  | _ => 0

/-- Explicit $22 \times 22$ QUBO matrix $\mathbf{Q} \in \mathbb{Z}^{22 \times 22}$ for
$(n, w, d, M) = (7, 3, 4, 7)$. -/
def exampleQuboMatrix : Matrix (Fin 22) (Fin 22) ℤ :=
  Matrix.of fun r c ↦ exampleQuboRowFun r.val c

/-- Optimal reduced binary vector $\mathbf{x}_{\mathrm{opt}} \in \mathbb{F}_2^{22}$ for the
$(7, 3, 4, 7)$ benchmark. -/
def exampleOptVec : Fin 22 → ZMod 2 :=
  ![1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0]

/-- Indexed codewords of the $(7, 3, 7, 4)$ Fano-plane code `exampleOptCode`. -/
def exampleOptWord : Fin 7 → Fin 7 → ZMod 2
  | 0 => ![1, 1, 1, 0, 0, 0, 0]
  | 1 => ![1, 0, 0, 1, 1, 0, 0]
  | 2 => ![1, 0, 0, 0, 0, 1, 1]
  | 3 => ![0, 1, 0, 1, 0, 1, 0]
  | 4 => ![0, 1, 0, 0, 1, 0, 1]
  | 5 => ![0, 0, 1, 1, 0, 0, 1]
  | 6 => ![0, 0, 1, 0, 1, 1, 0]

/-- Optimal Fano-plane $(7, 3, 7, 4)$ constant-weight code $\mathcal{C}_{\mathrm{opt}}$. -/
def exampleOptCode : Finset (Fin 7 → ZMod 2) :=
  Finset.univ.image exampleOptWord

private def combWordNat : ℕ → ℕ → ℕ → ℕ → ZMod 2
  | _, 0, _, _ => 0
  | 0, _ + 1, _, _ => 0
  | n + 1, w + 1, r, i =>
    if r < Nat.choose n w then
      if i = 0 then 1 else combWordNat n w r (i - 1)
    else
      if i = 0 then 0 else combWordNat n (w + 1) (r - Nat.choose n w) (i - 1)

private lemma combRow_eq_combWordNat : ∀ (n w : ℕ) (r : Fin (Nat.choose n w)) (i : Fin n),
    combRow n w r i = combWordNat n w r.val i.val
  | n, 0, _, i => by
    simp [combRow, combWordNat]
  | 0, w + 1, r, _ =>
    Fin.elim0 (by simpa using r)
  | n + 1, w + 1, r, i => by
    dsimp only [combRow, combWordNat]
    by_cases hr : r.val < Nat.choose n w
    · have heq : combEquiv n w r = Sum.inl ⟨r.val, hr⟩ := by
        rw [combEquiv_def]
        dsimp
        apply finSumFinEquiv.injective
        rw [Equiv.apply_symm_apply]
        ext
        simp
      rw [heq]
      simp only [hr, ↓reduceIte]
      cases i using Fin.cases with
      | zero => simp
      | succ j =>
        simp [combRow_eq_combWordNat n w ⟨r.val, hr⟩ j]
    · have hlt : r.val - Nat.choose n w < Nat.choose n (w + 1) := by
        have hlt_succ : r.val < Nat.choose (n + 1) (w + 1) := r.isLt
        have hch : Nat.choose (n + 1) (w + 1) = Nat.choose n w + Nat.choose n (w + 1) :=
          Nat.choose_succ_succ n w
        omega
      have heq : combEquiv n w r = Sum.inr ⟨r.val - Nat.choose n w, hlt⟩ := by
        rw [combEquiv_def]
        dsimp
        apply finSumFinEquiv.injective
        rw [Equiv.apply_symm_apply]
        ext
        simp [Nat.add_sub_cancel' (not_lt.mp hr)]
      rw [heq]
      simp only [hr, ↓reduceIte]
      cases i using Fin.cases with
      | zero => simp
      | succ j =>
        simp [combRow_eq_combWordNat n (w + 1) ⟨r.val - Nat.choose n w, hlt⟩ j]

private def redIdxNatBool (r : ℕ) : Bool :=
  decide (4 ≤ ∑ i : Fin 7,
    if combWordNat 7 3 r i.val ≠ (if i.val < 3 then 1 else 0) then 1 else 0)

private lemma mem_reducedCombIndices734_iff (r : Fin (Nat.choose 7 3)) :
    r ∈ reducedCombIndices 7 3 4 ↔ redIdxNatBool r.val = true := by
  rw [mem_reducedCombIndices, hammingDist, Finset.card_filter, redIdxNatBool, decide_eq_true_iff]
  have hsum : (∑ i : Fin 7, if combRow 7 3 r i ≠ firstRowWord 7 3 i then 1 else 0) =
      ∑ i : Fin 7, if combWordNat 7 3 r.val i.val ≠ (if i.val < 3 then 1 else 0) then 1 else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [combRow_eq_combWordNat 7 3 r i, firstRowWord_apply]
  rw [hsum]

private lemma choose_7_3_eq : Nat.choose 7 3 = 35 := by
  decide

/-- Exact reduced variable count $q_1 = 22$ for $(n, w, d) = (7, 3, 4)$. -/
theorem example_reducedCombNumVars_eq : reducedCombNumVars 7 3 4 = 22 := by
  rw [reducedCombNumVars_def]
  have hcard35 : (Finset.univ.filter fun r : Fin 35 ↦ redIdxNatBool r.val = true).card = 22 := by
    decide
  rw [← hcard35]
  refine Finset.card_bij (fun r _ ↦ Fin.cast choose_7_3_eq r) ?_ ?_ ?_
  · intro r hr
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (mem_reducedCombIndices734_iff r).mp hr⟩
  · intro r₁ _ r₂ _ h
    exact (Fin.cast_inj choose_7_3_eq).mp h
  · intro r hr
    refine ⟨Fin.cast choose_7_3_eq.symm r,
      (mem_reducedCombIndices734_iff _).mpr ?_, Fin.cast_cast _ _⟩
    simpa using (Finset.mem_filter.mp hr).2

private def exampleCombIdx : Fin 22 → Fin 35 :=
  ![9, 10, 11, 12, 13, 14, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34]

private lemma eq_of_strictMono_image_eq {N M : ℕ} {f g : Fin N → Fin M}
    (hf : StrictMono f) (hg : StrictMono g)
    (himg : Finset.univ.image f = Finset.univ.image g) : f = g := by
  ext r
  obtain ⟨k, hk, rfl⟩ : ∃ k : ℕ, ∃ hk : k < N, r = ⟨k, hk⟩ := ⟨r.val, r.isLt, rfl⟩
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hmem_f : f ⟨k, hk⟩ ∈ Finset.univ.image g :=
      himg ▸ Finset.mem_image_of_mem f (Finset.mem_univ _)
    obtain ⟨r₁, _, hr₁⟩ := Finset.mem_image.mp hmem_f
    have hmem_g : g ⟨k, hk⟩ ∈ Finset.univ.image f :=
      himg.symm ▸ Finset.mem_image_of_mem g (Finset.mem_univ _)
    obtain ⟨r₂, _, hr₂⟩ := Finset.mem_image.mp hmem_g
    have hle₁ : k ≤ r₁.val := by
      by_contra! hlt
      have heq_ih : f ⟨r₁.val, hlt.trans hk⟩ = g ⟨r₁.val, hlt.trans hk⟩ :=
        Fin.ext (ih r₁.val hlt (hlt.trans hk))
      have hlt_f : f ⟨r₁.val, hlt.trans hk⟩ < f ⟨k, hk⟩ := hf (Fin.mk_lt_mk.mpr hlt)
      rw [heq_ih, hr₁] at hlt_f
      exact lt_irrefl _ hlt_f
    have hle₂ : k ≤ r₂.val := by
      by_contra! hlt
      have heq_ih : f ⟨r₂.val, hlt.trans hk⟩ = g ⟨r₂.val, hlt.trans hk⟩ :=
        Fin.ext (ih r₂.val hlt (hlt.trans hk))
      have hlt_g : g ⟨r₂.val, hlt.trans hk⟩ < g ⟨k, hk⟩ := hg (Fin.mk_lt_mk.mpr hlt)
      rw [← heq_ih, hr₂] at hlt_g
      exact lt_irrefl _ hlt_g
    rcases eq_or_lt_of_le hle₁ with h1 | h1
    · have hr₁_eq : (⟨k, hk⟩ : Fin N) = r₁ := Fin.ext h1
      rw [← hr₁, hr₁_eq]
    · exfalso
      have hlt_g : g ⟨k, hk⟩ < g r₁ := hg (Fin.mk_lt_mk.mpr h1)
      rw [hr₁, ← hr₂] at hlt_g
      rcases eq_or_lt_of_le hle₂ with h2 | h2
      · have hr₂_eq : r₂ = ⟨k, hk⟩ := Fin.ext h2.symm
        rw [hr₂_eq] at hlt_g
        exact lt_irrefl _ hlt_g
      · exact lt_asymm hlt_g (hf (Fin.mk_lt_mk.mpr h2))

private lemma exampleCombIdx_strictMono : StrictMono exampleCombIdx := by
  have hdec : ∀ a b : Fin 22, a < b → exampleCombIdx a < exampleCombIdx b := by decide
  exact fun a b hab ↦ hdec a b hab

private lemma exampleCombIdx_mem (r : Fin 22) : redIdxNatBool (exampleCombIdx r).val = true := by
  revert r
  decide

private lemma exampleCombIdx_row (r : Fin 22) (c : Fin 7) :
    combWordNat 7 3 (exampleCombIdx r).val c.val = exampleRedRowFun r.val c := by
  revert r c
  decide

/-- Row-by-row agreement between `reducedCombRow 7 3 4` and `exampleReducedMatrix`. -/
theorem example_reducedCombRow_eq (r : Fin 22) (c : Fin 7) :
    reducedCombRow 7 3 4 (Fin.cast example_reducedCombNumVars_eq.symm r) c =
      exampleReducedMatrix r c := by
  rw [exampleReducedMatrix, Matrix.of_apply, reducedCombRow_apply]
  let f : Fin 22 → Fin (Nat.choose 7 3) :=
    fun i ↦ (reducedCombIndices 7 3 4).orderEmbOfFin rfl
      (Fin.cast example_reducedCombNumVars_eq.symm i)
  let g : Fin 22 → Fin (Nat.choose 7 3) :=
    fun i ↦ Fin.cast choose_7_3_eq.symm (exampleCombIdx i)
  have hf_strict : StrictMono f :=
    fun a b hab ↦ ((reducedCombIndices 7 3 4).orderEmbOfFin rfl).strictMono hab
  have hg_strict : StrictMono g :=
    fun a b hab ↦ exampleCombIdx_strictMono hab
  have hf_img : Finset.univ.image f = reducedCombIndices 7 3 4 := by
    refine Finset.eq_of_subset_of_card_le (fun i hi ↦ ?_) ?_
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.orderEmbOfFin_mem (reducedCombIndices 7 3 4) rfl _
    · rw [Finset.card_image_of_injective _ hf_strict.injective, Finset.card_univ,
        Fintype.card_fin, ← reducedCombNumVars_def, example_reducedCombNumVars_eq]
  have hg_img : Finset.univ.image g = reducedCombIndices 7 3 4 := by
    refine Finset.eq_of_subset_of_card_le (fun i hi ↦ ?_) ?_
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi
      rw [mem_reducedCombIndices734_iff]
      simpa [g] using exampleCombIdx_mem a
    · rw [Finset.card_image_of_injective _ hg_strict.injective, Finset.card_univ,
        Fintype.card_fin, ← reducedCombNumVars_def, example_reducedCombNumVars_eq]
  have heq_fn : f = g := eq_of_strictMono_image_eq hf_strict hg_strict (hf_img.trans hg_img.symm)
  change combRow 7 3 (f r) c = exampleRedRowFun r.val c
  rw [heq_fn, combRow_eq_combWordNat]
  simpa [g] using exampleCombIdx_row r c

/-- Exact exponential weight $l = 5$ for $(w, M, d) = (3, 7, 4)$. -/
theorem example_quboExp_eq : quboExp 3 7 4 = 5 := by
  rw [quboExp_def]
  have hch : (Nat.choose 7 2 : ℝ) = 21 := by norm_num [Nat.choose_two_right]
  have harg : 1 + 2 / (2 * ((3 : ℕ) : ℝ) - ((4 : ℕ) : ℝ)) = 2 := by norm_num
  rw [hch, harg]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlo : (4 : ℝ) * Real.log 2 < Real.log 21 := by
    simpa [Real.log_pow] using Real.log_lt_log (by norm_num) (by norm_num : (2 : ℝ) ^ 4 < 21)
  have hhi : Real.log 21 < (5 : ℝ) * Real.log 2 := by
    simpa [Real.log_pow] using Real.log_lt_log (by norm_num) (by norm_num : (21 : ℝ) < 2 ^ 5)
  have hdiv_lo : (4 : ℝ) < Real.log 21 / Real.log 2 := (lt_div_iff₀ hlog2).mpr hlo
  have hdiv_hi : Real.log 21 / Real.log 2 < 5 := (div_lt_iff₀ hlog2).mpr hhi
  apply le_antisymm
  · exact Nat.lt_succ_iff.mp ((Nat.floor_lt' (by omega)).mpr (by push_cast; linarith))
  · exact Nat.le_floor (by push_cast; linarith)

/-- Exact threshold bound $\overline{E}'_{\mathrm{min}} = 15$ and penalty coefficient
$\rho'' = 16$ for $(w, M, d) = (3, 7, 4)$. -/
theorem example_objMinUpperBound_and_penalty_eq :
    objMinUpperBound 3 7 4 = 15 ∧ quboPenaltyCoeffFast 3 7 4 = 16 := by
  have hmin : objMinUpperBound 3 7 4 = 15 := by
    rw [objMinUpperBound_def, example_quboExp_eq]
    norm_num [Nat.choose_two_right]
  refine ⟨hmin, ?_⟩
  rw [quboPenaltyCoeffFast_def, hmin]
  norm_num

/-- Exact objective upper bound $\overline{E}''_{\mathrm{max}} = 11488$ and qubit counts
$q_2'' = 15$ (fast QUBO) vs $q_2' = 22$ (reduced QUBO) for $(7, 3, 7, 4)$. -/
theorem example_quboBits_eq :
    quboMaxUpperBoundFast 7 3 7 4 = 11488 ∧
      quboBitsFast 7 3 7 4 = 15 ∧
      quboBitsRed 7 3 7 4 = 22 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmax_fast : quboMaxUpperBoundFast 7 3 7 4 = 11488 := by
    rw [quboMaxUpperBoundFast_def]
    dsimp only
    rw [example_reducedCombNumVars_eq, example_quboExp_eq,
      example_objMinUpperBound_and_penalty_eq.2]
    norm_num [Nat.choose_two_right]
  have hmax_red : quboMaxUpperBoundRed 7 3 7 4 = 1900000 := by
    rw [quboMaxUpperBoundRed_def]
    dsimp only
    rw [example_reducedCombNumVars_eq, quboPenaltyCoeffRed_def, example_reducedCombNumVars_eq,
      example_quboExp_eq]
    norm_num [Nat.choose_two_right]
  have hbits_fast : quboBitsFast 7 3 7 4 = 15 := by
    rw [quboBitsFast_def, hmax_fast, Real.logb]
    have hlo : (13 : ℝ) * Real.log 2 < Real.log 11488 := by
      simpa [Real.log_pow] using Real.log_lt_log (by norm_num) (by norm_num : (2 : ℝ) ^ 13 < 11488)
    have hhi : Real.log 11488 ≤ (14 : ℝ) * Real.log 2 := by
      simpa [Real.log_pow] using Real.log_le_log (by norm_num) (by norm_num : (11488 : ℝ) ≤ 2 ^ 14)
    have hdiv_lo : (13 : ℝ) < Real.log 11488 / Real.log 2 := (lt_div_iff₀ hlog2).mpr hlo
    have hdiv_hi : Real.log 11488 / Real.log 2 ≤ 14 := (div_le_iff₀ hlog2).mpr hhi
    have hceil : Nat.ceil (Real.log 11488 / Real.log 2) = 14 :=
      (Nat.ceil_eq_iff (by omega)).mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [hceil]
  have hbits_red : quboBitsRed 7 3 7 4 = 22 := by
    rw [quboBitsRed_def, hmax_red, Real.logb]
    have hlo : (20 : ℝ) * Real.log 2 < Real.log 1900000 := by
      simpa [Real.log_pow] using
        Real.log_lt_log (by norm_num) (by norm_num : (2 : ℝ) ^ 20 < 1900000)
    have hhi : Real.log 1900000 ≤ (21 : ℝ) * Real.log 2 := by
      simpa [Real.log_pow] using
        Real.log_le_log (by norm_num) (by norm_num : (1900000 : ℝ) ≤ 2 ^ 21)
    have hdiv_lo : (20 : ℝ) < Real.log 1900000 / Real.log 2 := (lt_div_iff₀ hlog2).mpr hlo
    have hdiv_hi : Real.log 1900000 / Real.log 2 ≤ 21 := (div_le_iff₀ hlog2).mpr hhi
    have hceil : Nat.ceil (Real.log 1900000 / Real.log 2) = 21 :=
      (Nat.ceil_eq_iff (by omega)).mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [hceil]
  exact ⟨hmax_fast, hbits_fast, hbits_red⟩

private lemma exampleQuboMatrix_diag (r : Fin 22) : exampleQuboMatrix r r = -176 := by
  revert r
  decide

private def checkExampleQuboUpper (r c : Fin 22) : Bool :=
  !decide (r < c) ||
    (exampleQuboMatrix r c ==
      (∑ i : Fin 7,
        (exampleRedRowFun r.val i).val * (exampleRedRowFun c.val i).val : ℤ) ^ 5 + 32)

private lemma exampleQuboMatrix_upper (r c : Fin 22) (hrc : r < c) :
    exampleQuboMatrix r c =
      (∑ i : Fin 7, (exampleRedRowFun r.val i).val * (exampleRedRowFun c.val i).val : ℤ) ^ 5 +
        32 := by
  have hdec : ∀ a b : Fin 22, checkExampleQuboUpper a b = true := by decide
  simpa [checkExampleQuboUpper, hrc] using hdec r c

private def checkExampleQuboLower (r c : Fin 22) : Bool :=
  !(decide (r ≠ c) && !decide (r < c)) || (exampleQuboMatrix r c == 0)

private lemma exampleQuboMatrix_lower (r c : Fin 22) (hne : r ≠ c) (hnlt : ¬ r < c) :
    exampleQuboMatrix r c = 0 := by
  have hdec : ∀ a b : Fin 22, checkExampleQuboLower a b = true := by decide
  simpa [checkExampleQuboLower, hne, hnlt] using hdec r c

/-- Entrywise agreement between `quboMatrixFast 7 3 7 4` and the $22 \times 22$ QUBO matrix
`exampleQuboMatrix`. -/
theorem example_quboMatrixFast_eq (r c : Fin 22) :
    quboMatrixFast 7 3 7 4
      (Fin.cast example_reducedCombNumVars_eq.symm r)
      (Fin.cast example_reducedCombNumVars_eq.symm c) =
      (exampleQuboMatrix r c : ℝ) := by
  rw [quboMatrixFast_apply]
  by_cases hrc : r = c
  · subst hrc
    simp only [↓reduceIte]
    rw [exampleQuboMatrix_diag r, example_objMinUpperBound_and_penalty_eq.2]
    norm_num
  · have hcast_ne : Fin.cast example_reducedCombNumVars_eq.symm r ≠
        Fin.cast example_reducedCombNumVars_eq.symm c :=
      fun h ↦ hrc ((Fin.cast_inj _).mp h)
    simp only [hcast_ne, ↓reduceIte]
    by_cases hlt : r < c
    · have hcast_lt : Fin.cast example_reducedCombNumVars_eq.symm r <
          Fin.cast example_reducedCombNumVars_eq.symm c := hlt
      simp only [hcast_lt, ↓reduceIte]
      rw [exampleQuboMatrix_upper r c hlt, example_quboExp_eq,
        example_objMinUpperBound_and_penalty_eq.2, binaryDot_def]
      have hsum_eq : (∑ i : Fin 7,
          (reducedCombRow 7 3 4 (Fin.cast example_reducedCombNumVars_eq.symm r) i).val *
          (reducedCombRow 7 3 4 (Fin.cast example_reducedCombNumVars_eq.symm c) i).val) =
          ∑ i : Fin 7, (exampleRedRowFun r.val i).val * (exampleRedRowFun c.val i).val := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hr_eq := example_reducedCombRow_eq r i
        have hc_eq := example_reducedCombRow_eq c i
        rw [exampleReducedMatrix, Matrix.of_apply] at hr_eq hc_eq
        rw [hr_eq, hc_eq]
      rw [hsum_eq]
      push_cast
      norm_num
    · have hcast_nlt : ¬ (Fin.cast example_reducedCombNumVars_eq.symm r <
          Fin.cast example_reducedCombNumVars_eq.symm c) := hlt
      simp only [hcast_nlt, ↓reduceIte]
      rw [exampleQuboMatrix_lower r c hrc hlt]
      norm_num

/-- Verification that `exampleOptCode` is a valid `(7, 3, 7, 4)` binary constant-weight code
(Fano plane). -/
theorem exampleOptCode_isConstantWeightCode :
    IsConstantWeightCode 7 3 7 4 exampleOptCode := by
  have hinj : Function.Injective exampleOptWord := by decide
  have hwt : ∀ i : Fin 7, hammingNorm (exampleOptWord i) = 3 := by decide
  have hdist : ∀ i j : Fin 7, i ≠ j → 4 ≤ hammingDist (exampleOptWord i) (exampleOptWord j) := by
    decide
  rw [isConstantWeightCode_iff, exampleOptCode]
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  · intro c hc
    rcases Finset.mem_image.mp hc with ⟨i, _, rfl⟩
    exact hwt i
  · intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
    exact hdist i j (fun hij ↦ hxy (hij ▸ rfl))

private lemma exampleOpt_row_mem_iff (c : Fin 7 → ZMod 2) :
    (c = firstRowWord 7 3 ∨
      ∃ r : Fin 22, exampleOptVec r ≠ 0 ∧ exampleRedRowFun r.val = c) ↔
    ∃ i : Fin 7, exampleOptWord i = c := by
  constructor
  · rintro (rfl | ⟨r, hr, rfl⟩)
    · refine ⟨0, ?_⟩
      decide
    · fin_cases r <;> first
        | exact absurd rfl hr
        | exact ⟨1, by decide⟩
        | exact ⟨2, by decide⟩
        | exact ⟨3, by decide⟩
        | exact ⟨4, by decide⟩
        | exact ⟨5, by decide⟩
        | exact ⟨6, by decide⟩
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact Or.inl (by decide)
    · exact Or.inr ⟨0, by decide, by decide⟩
    · exact Or.inr ⟨5, by decide, by decide⟩
    · exact Or.inr ⟨7, by decide, by decide⟩
    · exact Or.inr ⟨10, by decide, by decide⟩
    · exact Or.inr ⟨14, by decide, by decide⟩
    · exact Or.inr ⟨15, by decide, by decide⟩

/-- Verification that `exampleOptVec` decodes to `exampleOptCode`. -/
theorem example_codeOfRedVec_eq :
    codeOfRedVec 7 3 4 (exampleOptVec ∘ Fin.cast example_reducedCombNumVars_eq) =
      exampleOptCode := by
  rw [codeOfRedVec_def, exampleOptCode]
  ext c
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and, Function.comp_apply]
  have hex_eq : (∃ r : Fin (reducedCombNumVars 7 3 4),
      exampleOptVec (Fin.cast example_reducedCombNumVars_eq r) ≠ 0 ∧
      reducedCombRow 7 3 4 r = c) ↔
      ∃ r : Fin 22, exampleOptVec r ≠ 0 ∧ exampleRedRowFun r.val = c := by
    constructor
    · rintro ⟨r, hr, rfl⟩
      refine ⟨Fin.cast example_reducedCombNumVars_eq r, hr, ?_⟩
      ext i
      have h := example_reducedCombRow_eq (Fin.cast example_reducedCombNumVars_eq r) i
      rw [exampleReducedMatrix, Matrix.of_apply] at h
      exact h.symm
    · rintro ⟨r, hr, rfl⟩
      have hcast : Fin.cast example_reducedCombNumVars_eq
          (Fin.cast example_reducedCombNumVars_eq.symm r) = r := by ext; simp only [Fin.val_cast]
      refine ⟨Fin.cast example_reducedCombNumVars_eq.symm r, by rw [hcast]; exact hr, ?_⟩
      ext i
      have h := example_reducedCombRow_eq r i
      rw [exampleReducedMatrix, Matrix.of_apply] at h
      exact h
  rw [hex_eq]
  exact exampleOpt_row_mem_iff c

/-- Verification that `exampleOptVec` achieves $E''(\mathbf{x}_{\mathrm{opt}}) =
\mathbf{x}_{\mathrm{opt}}^{\mathrm{T}} \mathbf{Q} \mathbf{x}_{\mathrm{opt}} + 576 = 15$. -/
theorem example_quboObjFast_opt :
    quboObjFast 7 3 7 4 (exampleOptVec ∘ Fin.cast example_reducedCombNumVars_eq) = 15 ∧
      dotProduct (fun r ↦ ((exampleOptVec r).val : ℤ))
        (exampleQuboMatrix *ᵥ (fun r ↦ ((exampleOptVec r).val : ℤ))) + 576 = 15 := by
  have hquad_int : dotProduct (fun r ↦ ((exampleOptVec r).val : ℤ))
      (exampleQuboMatrix *ᵥ (fun r ↦ ((exampleOptVec r).val : ℤ))) + 576 = 15 := by
    simp only [dotProduct, Matrix.mulVec, exampleQuboMatrix, Matrix.of_apply]
    decide
  refine ⟨?_, hquad_int⟩
  rw [quboObjFast_eq_quadForm, example_objMinUpperBound_and_penalty_eq.2]
  have heq_sum : dotProduct
      (fun r ↦ (((exampleOptVec ∘ Fin.cast example_reducedCombNumVars_eq) r).val : ℝ))
      (quboMatrixFast 7 3 7 4 *ᵥ
        (fun r ↦ (((exampleOptVec ∘ Fin.cast example_reducedCombNumVars_eq) r).val : ℝ))) =
      ((dotProduct (fun r ↦ ((exampleOptVec r).val : ℤ))
        (exampleQuboMatrix *ᵥ (fun r ↦ ((exampleOptVec r).val : ℤ))) : ℤ) : ℝ) := by
    simp only [dotProduct, Matrix.mulVec, Function.comp_apply]
    rw [← Equiv.sum_comp (Fin.castOrderIso example_reducedCombNumVars_eq.symm).toEquiv]
    simp only [RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, Fin.cast_cast, Fin.cast_eq_self]
    push_cast
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    congr 1
    rw [← Equiv.sum_comp (Fin.castOrderIso example_reducedCombNumVars_eq.symm).toEquiv]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, Fin.cast_cast, Fin.cast_eq_self]
    rw [example_quboMatrixFast_eq r c]
  rw [heq_sum]
  have hquad_real : ((dotProduct (fun r ↦ ((exampleOptVec r).val : ℤ))
      (exampleQuboMatrix *ᵥ (fun r ↦ ((exampleOptVec r).val : ℤ))) : ℤ) : ℝ) = -561 := by
    exact_mod_cast (by omega : dotProduct (fun r ↦ ((exampleOptVec r).val : ℤ))
      (exampleQuboMatrix *ᵥ (fun r ↦ ((exampleOptVec r).val : ℤ))) = -561)
  rw [hquad_real]
  norm_num

private lemma nat_choose_two_ge_two_mul_sub_three (k : ℕ) :
    2 * k ≤ Nat.choose k 2 + 3 := by
  rw [Nat.choose_two_right]
  rcases Nat.even_mul_pred_self k with ⟨m, hm⟩
  have h1 : k * (k - 1) / 2 = m := by rw [hm]; omega
  rw [h1]
  rcases k with _ | _ | k
  · omega
  · omega
  · have hmul : (k + 2) * (k + 1) = 2 * m := by
      calc (k + 2) * (k + 1) = (k + 1 + 1) * (k + 1 + 1 - 1) := rfl
        _ = m + m := hm
        _ = 2 * m := (two_mul m).symm
    zify at hmul ⊢
    nlinarith [sq_nonneg ((k : ℤ) - 1)]

private lemma nat_pow_five_ge_self (m : ℕ) : m ≤ m ^ 5 := by
  rcases m with _ | m
  · simp
  · exact Nat.le_self_pow (by decide) (m + 1)

private lemma penaltyRed_ge_one_of_card_ne_six
    {x : Fin (reducedCombNumVars 7 3 4) → ZMod 2}
    (hcard : (Finset.univ.filter fun r ↦ x r ≠ 0).card ≠ 6) :
    1 ≤ quboPenaltyRed 7 3 7 4 x := by
  set S : Finset (Fin (reducedCombNumVars 7 3 4)) := Finset.univ.filter fun r ↦ x r ≠ 0
  rw [quboPenaltyRed_def]
  have hsum : (∑ r : Fin (reducedCombNumVars 7 3 4), (x r).val) = S.card := by
    rw [Finset.card_filter]
    exact Finset.sum_congr rfl fun r _ ↦ zmod2_val_eq_ite_fb (x r)
  rw [hsum]
  have h1 : (1 : ℝ) ≤ |((S.card : ℝ) - ((7 - 1 : ℕ) : ℝ))| := by
    rcases lt_or_gt_of_ne hcard with hlt | hgt
    · have hlt' : (S.card : ℝ) + 1 ≤ ((7 - 1 : ℕ) : ℝ) := by exact_mod_cast hlt
      rw [abs_of_neg (by linarith)]; linarith
    · have hgt' : ((7 - 1 : ℕ) : ℝ) + 1 ≤ (S.card : ℝ) := by exact_mod_cast hgt
      rw [abs_of_pos (by linarith)]; linarith
  calc (1 : ℝ) = (1 : ℝ) ^ 2 := by ring
    _ ≤ |((S.card : ℝ) - ((7 - 1 : ℕ) : ℝ))| ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
    _ = ((S.card : ℝ) - ((7 - 1 : ℕ) : ℝ)) ^ 2 := sq_abs _

/-- **Global optimality verification for $(7, 3, 4, 7)$**: every binary vector
$\mathbf{x} \in \mathbb{F}_2^{22}$ satisfies $15 \le E''(\mathbf{x})$, so `exampleOptVec`
is a global minimizer of `quboObjFast 7 3 7 4`. -/
theorem example_quboObjFast_ge_fifteen (x : Fin (reducedCombNumVars 7 3 4) → ZMod 2) :
    15 ≤ quboObjFast 7 3 7 4 x := by
  classical
  set S : Finset (Fin (reducedCombNumVars 7 3 4)) := Finset.univ.filter fun r ↦ x r ≠ 0
  by_cases hcard : S.card = 6
  · have hcost_ge : 15 ≤ quboCostRed 7 3 7 4 x := by
      rw [quboCostRed_def, example_quboExp_eq]
      let row : Fin (reducedCombNumVars 7 3 4) → Fin 7 → ZMod 2 := reducedCombRow 7 3 4
      let P : Finset (Fin (reducedCombNumVars 7 3 4) × Fin (reducedCombNumVars 7 3 4)) :=
        (S ×ˢ S).filter fun p ↦ p.1 < p.2
      have hsum_P : (∑ r : Fin (reducedCombNumVars 7 3 4),
          ∑ r' ∈ Finset.univ.filter (fun r' ↦ r < r'),
            (binaryDot (row r) (row r') : ℝ) ^ 5 * ((x r).val : ℝ) * ((x r').val : ℝ)) =
          ((∑ p ∈ P, binaryDot (row p.1) (row p.2) ^ 5 : ℕ) : ℝ) := by
        have hstep1 : (∑ r : Fin (reducedCombNumVars 7 3 4),
            ∑ r' ∈ Finset.univ.filter (fun r' ↦ r < r'),
              (binaryDot (row r) (row r') : ℝ) ^ 5 * ((x r).val : ℝ) * ((x r').val : ℝ)) =
            ∑ r : Fin (reducedCombNumVars 7 3 4),
              ∑ r' ∈ Finset.univ.filter (fun r' ↦ r < r'),
                if r ∈ S ∧ r' ∈ S then ((binaryDot (row r) (row r') ^ 5 : ℕ) : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun r' _ ↦ ?_
          split_ifs with hrr'
          · have hx1 : (x r).val = 1 := by
              rw [zmod2_eq_one_of_ne_zero_fb (Finset.mem_filter.mp hrr'.1).2]; rfl
            have hx2 : (x r').val = 1 := by
              rw [zmod2_eq_one_of_ne_zero_fb (Finset.mem_filter.mp hrr'.2).2]; rfl
            rw [hx1, hx2]
            push_cast
            ring
          · rw [not_and_or] at hrr'
            rcases hrr' with hr0 | hr'0
            · have h1 : x r = 0 := by
                by_contra hne
                exact hr0 (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hne⟩)
              simp [h1]
            · have h2 : x r' = 0 := by
                by_contra hne
                exact hr'0 (Finset.mem_filter.mpr ⟨Finset.mem_univ r', hne⟩)
              simp [h2]
        have hsig : (∑ r : Fin (reducedCombNumVars 7 3 4),
            ∑ r' ∈ Finset.univ.filter (fun r' ↦ r < r'),
              if r ∈ S ∧ r' ∈ S then ((binaryDot (row r) (row r') ^ 5 : ℕ) : ℝ) else 0) =
            ∑ q ∈ (Finset.univ : Finset (Fin (reducedCombNumVars 7 3 4))).sigma
              (fun r ↦ Finset.univ.filter (fun r' ↦ r < r')),
              if q.1 ∈ S ∧ q.2 ∈ S then ((binaryDot (row q.1) (row q.2) ^ 5 : ℕ) : ℝ) else 0 :=
          Finset.sum_sigma' Finset.univ (fun r ↦ Finset.univ.filter (fun r' ↦ r < r'))
            (fun r r' ↦ if r ∈ S ∧ r' ∈ S then ((binaryDot (row r) (row r') ^ 5 : ℕ) : ℝ) else 0)
        have hbij : (∑ p ∈ P, binaryDot (row p.1) (row p.2) ^ 5) =
            ∑ q ∈ (Finset.univ : Finset (Fin (reducedCombNumVars 7 3 4))).sigma
              (fun r ↦ Finset.univ.filter (fun r' ↦ r < r')),
              if q.1 ∈ S ∧ q.2 ∈ S then binaryDot (row q.1) (row q.2) ^ 5 else 0 := by
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun p _ ↦ ⟨p.1, p.2⟩) ?_ ?_ ?_ ?_
          · intro ⟨a, b⟩ hab
            simp only [P, Finset.mem_filter, Finset.mem_product] at hab
            exact Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_univ a,
              Finset.mem_filter.mpr ⟨Finset.mem_univ b, hab.2⟩⟩, hab.1⟩
          · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
            obtain ⟨rfl, hb⟩ := Sigma.ext_iff.mp h
            exact Prod.ext rfl (eq_of_heq hb)
          · intro ⟨a, b⟩ hab
            rcases Finset.mem_filter.mp hab with ⟨hσ, hS⟩
            rcases Finset.mem_sigma.mp hσ with ⟨_, hb⟩
            exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr hS,
              (Finset.mem_filter.mp hb).2⟩, rfl⟩
          · intro ⟨a, b⟩ _; rfl
        rw [hstep1, hsig, hbij]
        push_cast
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        split_ifs <;> simp
      have hdot_sum : 15 ≤ ∑ p ∈ P, binaryDot (row p.1) (row p.2) := by
        let colSum : Fin 7 → ℕ := fun j ↦ (S.filter fun r ↦ row r j ≠ 0).card
        have hcol_total : (∑ j : Fin 7, colSum j) = 18 := by
          have hwt : ∀ r ∈ S, (∑ j : Fin 7, if row r j ≠ 0 then 1 else 0) = 3 := by
            intro r _
            have hw3 : hammingNorm (row r) = 3 := by
              change hammingNorm (reducedCombRow 7 3 4 r) = 3
              rw [reducedCombRow_apply]
              exact hammingNorm_combRow (by omega) _
            simpa [hammingNorm, Finset.card_filter] using hw3
          calc (∑ j : Fin 7, colSum j)
              = ∑ j : Fin 7, ∑ r ∈ S, (if row r j ≠ 0 then 1 else 0) := by
                  refine Finset.sum_congr rfl fun j _ ↦ ?_
                  change (S.filter fun r ↦ row r j ≠ 0).card = _
                  rw [Finset.card_filter]
            _ = ∑ r ∈ S, ∑ j : Fin 7, (if row r j ≠ 0 then 1 else 0) := Finset.sum_comm
            _ = ∑ _r ∈ S, 3 := Finset.sum_congr rfl hwt
            _ = 18 := by rw [Finset.sum_const, smul_eq_mul, hcard]
        have hswap_dot : (∑ p ∈ P, binaryDot (row p.1) (row p.2)) =
            ∑ j : Fin 7, Nat.choose (colSum j) 2 := by
          have hterm_dot : ∀ p ∈ P, binaryDot (row p.1) (row p.2) =
              ∑ j : Fin 7, if row p.1 j ≠ 0 ∧ row p.2 j ≠ 0 then 1 else 0 := by
            intro p _
            rw [binaryDot_eq_card_filter, Finset.card_filter]
          rw [Finset.sum_congr rfl hterm_dot, Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          let Sj := S.filter fun r ↦ row r j ≠ 0
          let Pj := (Sj ×ˢ Sj).filter fun p ↦ p.1 < p.2
          have hfilter_eq : P.filter (fun p ↦ row p.1 j ≠ 0 ∧ row p.2 j ≠ 0) = Pj := by
            ext ⟨a, b⟩
            simp only [P, Pj, Sj, Finset.mem_filter, Finset.mem_product]
            tauto
          have hsum_j : (∑ p ∈ P, if row p.1 j ≠ 0 ∧ row p.2 j ≠ 0 then 1 else 0) = Pj.card := by
            rw [← Finset.card_filter, hfilter_eq]
          rw [hsum_j]
          have hdisj : Disjoint Pj (Pj.image Prod.swap) := by
            rw [Finset.disjoint_left]
            rintro ⟨a, b⟩ h1 h2
            simp only [Pj, Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.exists,
              Prod.swap_prod_mk, Prod.ext_iff] at h1 h2
            rcases h2 with ⟨c, d, ⟨_, hcd⟩, rfl, rfl⟩
            exact lt_asymm h1.2 hcd
          have hunion : Pj ∪ Pj.image Prod.swap = Sj.offDiag := by
            ext ⟨a, b⟩
            simp only [Pj, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
              Finset.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.ext_iff, Finset.mem_offDiag]
            constructor
            · rintro (⟨⟨ha, hb⟩, hab⟩ | ⟨c, d, ⟨⟨hc, hd⟩, hcd⟩, rfl, rfl⟩)
              · exact ⟨ha, hb, ne_of_lt hab⟩
              · exact ⟨hd, hc, ne_of_gt hcd⟩
            · rintro ⟨ha, hb, hab⟩
              rcases lt_or_gt_of_ne hab with hlt | hgt
              · exact Or.inl ⟨⟨ha, hb⟩, hlt⟩
              · exact Or.inr ⟨b, a, ⟨⟨hb, ha⟩, hgt⟩, rfl, rfl⟩
          have h2 : 2 * Pj.card = Sj.card * (Sj.card - 1) := by
            have hu := congrArg Finset.card hunion
            rw [Finset.card_union_of_disjoint hdisj,
              Finset.card_image_of_injective _ Prod.swap_injective, Finset.offDiag_card,
              ← Nat.mul_sub_one] at hu
            omega
          rw [Nat.choose_two_right]
          rcases Nat.even_mul_pred_self Sj.card with ⟨k, hk⟩
          rw [hk] at h2 ⊢
          omega
        have hcol_ineq : 2 * (∑ j : Fin 7, colSum j) ≤
            (∑ j : Fin 7, Nat.choose (colSum j) 2) + 21 := by
          rw [Finset.mul_sum]
          have hsum_le := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin 7))) ↦
            nat_choose_two_ge_two_mul_sub_three (colSum j)
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul] at hsum_le
          omega
        rw [hswap_dot]
        omega
      have hpow_sum : 15 ≤ ∑ p ∈ P, binaryDot (row p.1) (row p.2) ^ 5 :=
        hdot_sum.trans (Finset.sum_le_sum fun p _ ↦ nat_pow_five_ge_self _)
      rw [hsum_P]
      exact_mod_cast hpow_sum
    have hpen_nn : 0 ≤ quboPenaltyCoeffFast 3 7 4 * quboPenaltyRed 7 3 7 4 x := by
      rw [example_objMinUpperBound_and_penalty_eq.2, quboPenaltyRed_def]
      positivity
    rw [quboObjFast_def]
    linarith
  · have hpen_ge : 1 ≤ quboPenaltyRed 7 3 7 4 x := penaltyRed_ge_one_of_card_ne_six hcard
    have hcost_nn : 0 ≤ quboCostRed 7 3 7 4 x := by
      rw [quboCostRed_def]
      exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
    rw [quboObjFast_def, example_objMinUpperBound_and_penalty_eq.2]
    linarith

end SpecificExample

/-! ### Joint Intended-Domain Non-Vacuity Witnesses (Theorems 4, 5, and Fano GAS) -/

section NonVacuityWitnesses

/-- Indexed codewords of `branch2WitnessCode`. -/
def branch2Word : Fin 6 → Fin 10 → ZMod 2
  | 0 => ![1, 1, 1, 1, 1, 0, 0, 0, 0, 0]
  | 1 => ![1, 1, 0, 0, 0, 1, 1, 1, 0, 0]
  | 2 => ![1, 0, 1, 0, 0, 1, 0, 0, 1, 1]
  | 3 => ![0, 1, 0, 1, 0, 0, 1, 0, 1, 1]
  | 4 => ![0, 0, 1, 0, 1, 0, 1, 1, 1, 0]
  | 5 => ![0, 0, 0, 1, 1, 1, 0, 1, 0, 1]

/-- Explicit `(10, 5, 6, 6)` binary constant-weight code witnessing the
$2 \le w - \lceil d / 2 \rceil$ regime of the solution-count lower bound. -/
def branch2WitnessCode : Finset (Fin 10 → ZMod 2) :=
  Finset.univ.image branch2Word

private lemma branch2WitnessCode_isConstantWeightCode :
    IsConstantWeightCode 10 5 6 6 branch2WitnessCode := by
  have hinj : Function.Injective branch2Word := by decide
  have hwt : ∀ i : Fin 6, hammingNorm (branch2Word i) = 5 := by decide
  have hdist : ∀ i j : Fin 6, i ≠ j → 6 ≤ hammingDist (branch2Word i) (branch2Word j) := by
    decide
  rw [isConstantWeightCode_iff, branch2WitnessCode]
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  · intro c hc
    rcases Finset.mem_image.mp hc with ⟨i, _, rfl⟩
    exact hwt i
  · intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
    exact hdist i j (fun hij ↦ hxy (hij ▸ rfl))

/-- **Joint intended-domain non-vacuity for the $w - \lceil d / 2 \rceil = 1$ solution-count
lower bound and BBHT rotation-parameter upper bound**: at $(n, w, M, d) = (7, 3, 7, 4)$
($q_1 = 22$), all hypotheses ($w < d$, $w \le n$, $A(6, 4, 3) < 6$, feasibility, and
$2 t \le 2^{22}$) are jointly inhabited, yielding $\underline{t} = 6 \le t$ and a
minimizer $k_{\mathrm{opt}} \in [1, \lceil \frac{1 + \sqrt{2}}{2}
\sqrt{2^{22} / 6} \rceil]$. -/
theorem theorem4_branch1_and_theorem5_witness :
    3 < 4 ∧ 3 ≤ 7 ∧
      TauCeti.maxHammingConstWeightCodeCard 2 (7 - 1) 4 3 < 7 - 1 ∧
      (∃ C : Finset (Fin 7 → ZMod 2), IsConstantWeightCode 7 3 7 4 C) ∧
      solutionCountLowerBound 3 4 = 6 ∧
      solutionCountLowerBound 3 4 ≤ solutionCount 7 3 7 4 ∧
      (∃ k_opt ∈ Set.Icc (1 : ℝ)
          (bbhtUpperBoundCeil (solutionCountLowerBound 3 4 : ℝ)
            ((2 : ℝ) ^ reducedCombNumVars 7 3 4) : ℝ),
        IsMinOn (bbhtExpectedCost (solutionCount 7 3 7 4 : ℝ)
          ((2 : ℝ) ^ reducedCombNumVars 7 3 4)) (Set.Ici 1) k_opt) := by
  classical
  have hjohnson : TauCeti.maxHammingConstWeightCodeCard 2 (7 - 1) 4 3 ≤ 4 := by
    have hden : (0 : ℝ) < (4 : ℝ) - 2 * 3 + (2 : ℝ) * 3 ^ 2 / (((2 : ℝ) - 1) * 6) := by
      norm_num
    have hjb := TauCeti.maxHammingConstWeightCodeCard_le_restrictedJohnson
      (q := 2) (n := 6) (d := 4) (w := 3) (by decide) (by decide) hden
    have hfl : Nat.floor ((4 : ℝ) / ((4 : ℝ) - 2 * 3 + (2 : ℝ) * 3 ^ 2 / (((2 : ℝ) - 1) * 6))) =
        4 := by
      norm_num
    simpa [hfl] using hjb
  have hex : ∃ C : Finset (Fin 7 → ZMod 2), IsConstantWeightCode 7 3 7 4 C :=
    ⟨exampleOptCode, exampleOptCode_isConstantWeightCode⟩
  have hlb_eq : solutionCountLowerBound 3 4 = 6 := by
    rw [solutionCountLowerBound_of_sub_eq_one (by decide)]
    decide
  have hlb_le : solutionCountLowerBound 3 4 ≤ solutionCount 7 3 7 4 :=
    solutionCountLowerBound_le_solutionCount (by omega) (by omega) (by omega) hex
  have hsol_le_pow : 2 * solutionCount 7 3 7 4 ≤ 2 ^ reducedCombNumVars 7 3 4 := by
    rw [← solutionFastQuboSet_card_eq_solutionCount (by omega) (by decide) (by omega) (by omega)
      (by omega)]
    set S := solutionFastQuboSet 7 3 7 4
    let flip : (Fin (reducedCombNumVars 7 3 4) → ZMod 2) →
        (Fin (reducedCombNumVars 7 3 4) → ZMod 2) := fun x r ↦ 1 + x r
    have hflip_invol : Function.Involutive flip := by
      intro x
      ext r
      dsimp only [flip]
      have h1 : ∀ a : ZMod 2, 1 + (1 + a) = a := by decide
      exact h1 (x r)
    have hsupp6 : ∀ x ∈ S, (Finset.univ.filter fun r ↦ x r ≠ 0).card = 6 := by
      intro x hx
      by_contra hne
      have hpen := penaltyRed_ge_one_of_card_ne_six hne
      have hcost_nn : 0 ≤ quboCostRed 7 3 7 4 x := by
        rw [quboCostRed_def]
        exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
      have hobj_lt := mem_solutionFastQuboSet.mp hx
      rw [quboObjFast_def, example_objMinUpperBound_and_penalty_eq.1,
        example_objMinUpperBound_and_penalty_eq.2] at hobj_lt
      linarith
    have hdisj : Disjoint S (S.image flip) := by
      rw [Finset.disjoint_left]
      intro y hyS hyImg
      rcases Finset.mem_image.mp hyImg with ⟨x, hxS, rfl⟩
      have hx6 := hsupp6 x hxS
      have hy6 := hsupp6 (flip x) hyS
      have hcompl : (Finset.univ.filter fun r ↦ flip x r ≠ 0) =
          (Finset.univ.filter fun r ↦ x r ≠ 0)ᶜ := by
        ext r
        simp only [flip, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
        have h1 : ∀ a : ZMod 2, (1 + a ≠ 0 ↔ ¬ (a ≠ 0)) := by decide
        exact h1 (x r)
      have hsum_card := Finset.card_add_card_compl (Finset.univ.filter fun r ↦ x r ≠ 0)
      rw [← hcompl, hx6, hy6, Fintype.card_fin, example_reducedCombNumVars_eq] at hsum_card
      omega
    have hunion : (S ∪ S.image flip).card ≤
        (Finset.univ : Finset (Fin (reducedCombNumVars 7 3 4) → ZMod 2)).card :=
      Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ hflip_invol.injective, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, ZMod.card 2] at hunion
    omega
  obtain ⟨_, _, k_opt, hk_mem, _, hk_min, _⟩ := exists_isMinOn_bbhtExpectedCost_qubo
    (reducedCombNumVars 7 3 4)
    (t_lower := (solutionCountLowerBound 3 4 : ℝ)) (t := (solutionCount 7 3 7 4 : ℝ))
    (by rw [hlb_eq]; norm_num) (by exact_mod_cast hlb_le) (by exact_mod_cast hsol_le_pow)
  exact ⟨by omega, by omega, by omega, hex, hlb_eq, hlb_le, ⟨k_opt, hk_mem, hk_min⟩⟩

/-- **Joint intended-domain non-vacuity for the $2 \le w - \lceil d / 2 \rceil$ solution-count
lower bound**: at $(n, w, M, d) = (10, 5, 6, 6)$, all hypotheses ($w < d$, $w \le n$,
$A(9, 6, 5) < 5$, feasibility, and $w - \lceil d / 2 \rceil = 2$) are jointly inhabited, yielding
$\underline{t} = 10 \le t$. -/
theorem theorem4_branch2_intended_domain_witness :
    5 < 6 ∧ 5 ≤ 10 ∧
      TauCeti.maxHammingConstWeightCodeCard 2 (10 - 1) 6 5 < 6 - 1 ∧
      (∃ C : Finset (Fin 10 → ZMod 2), IsConstantWeightCode 10 5 6 6 C) ∧
      2 ≤ 5 - (6 + 1) / 2 ∧
      solutionCountLowerBound 5 6 = 10 ∧
      solutionCountLowerBound 5 6 ≤ solutionCount 10 5 6 6 := by
  have hjohnson : TauCeti.maxHammingConstWeightCodeCard 2 (10 - 1) 6 5 ≤ 3 := by
    have hden : (0 : ℝ) < (6 : ℝ) - 2 * 5 + (2 : ℝ) * 5 ^ 2 / (((2 : ℝ) - 1) * 9) := by
      norm_num
    have hjb := TauCeti.maxHammingConstWeightCodeCard_le_restrictedJohnson
      (q := 2) (n := 9) (d := 6) (w := 5) (by decide) (by decide) hden
    have hfl : Nat.floor ((6 : ℝ) / ((6 : ℝ) - 2 * 5 + (2 : ℝ) * 5 ^ 2 / (((2 : ℝ) - 1) * 9))) =
        3 := by
      rw [Nat.floor_eq_iff (by positivity)]
      norm_num
    simpa [hfl] using hjb
  have hex : ∃ C : Finset (Fin 10 → ZMod 2), IsConstantWeightCode 10 5 6 6 C :=
    ⟨branch2WitnessCode, branch2WitnessCode_isConstantWeightCode⟩
  have hlb_eq : solutionCountLowerBound 5 6 = 10 := by
    rw [solutionCountLowerBound_of_two_le_sub (by decide)]
    decide
  exact ⟨by omega, by omega, by omega, hex, by omega, hlb_eq,
    solutionCountLowerBound_le_solutionCount (by omega) (by omega) (by omega) hex⟩

/-- Reduced optimal Fano assignment transported to `Fin (reducedCombNumVars 7 3 4) → ZMod 2`. -/
abbrev fanoOptRedVec : Fin (reducedCombNumVars 7 3 4) → ZMod 2 :=
  exampleOptVec ∘ Fin.cast example_reducedCombNumVars_eq

/-- **End-to-end Fano-plane GAS pipeline witness**: at $(n, w, M, d) = (7, 3, 7, 4)$,
`exampleOptVec` is a global minimizer of `quboObjFast 7 3 7 4` in `solutionFastQuboSet 7 3 7 4`
that decodes to the $(7, 3, 7, 4)$ code `exampleOptCode` and satisfies the two's-complement oracle
range condition on $q_1 + q_2'' = 22 + 15 = 37$ qubits. -/
theorem fano_end_to_end_gas_witness :
    (∀ x : Fin (reducedCombNumVars 7 3 4) → ZMod 2,
      quboObjFast 7 3 7 4 fanoOptRedVec ≤ quboObjFast 7 3 7 4 x) ∧
      fanoOptRedVec ∈ solutionFastQuboSet 7 3 7 4 ∧
      IsConstantWeightCode 7 3 7 4 (codeOfRedVec 7 3 4 fanoOptRedVec) ∧
      (1 ≤ quboBitsFast 7 3 7 4 ∧ ∀ x : Fin (reducedCombNumVars 7 3 4) → ZMod 2,
        -(2 : ℤ) ^ (quboBitsFast 7 3 7 4 - 1) ≤
            quboObjFastInt 7 3 7 4 x - quboFastThresholdInt 3 7 4 ∧
          quboObjFastInt 7 3 7 4 x - quboFastThresholdInt 3 7 4 <
            (2 : ℤ) ^ (quboBitsFast 7 3 7 4 - 1)) := by
  let x_opt : Fin (reducedCombNumVars 7 3 4) → ZMod 2 := fanoOptRedVec
  have hopt15 : quboObjFast 7 3 7 4 x_opt = 15 := example_quboObjFast_opt.1
  have hmin : ∀ x : Fin (reducedCombNumVars 7 3 4) → ZMod 2,
      quboObjFast 7 3 7 4 x_opt ≤ quboObjFast 7 3 7 4 x := fun x ↦
    hopt15 ▸ example_quboObjFast_ge_fifteen x
  have hmem : x_opt ∈ solutionFastQuboSet 7 3 7 4 := by
    rw [mem_solutionFastQuboSet, hopt15, example_objMinUpperBound_and_penalty_eq.1]
    norm_num
  have hcode : IsConstantWeightCode 7 3 7 4 (codeOfRedVec 7 3 4 x_opt) := by
    rw [show codeOfRedVec 7 3 4 x_opt = exampleOptCode from example_codeOfRedVec_eq]
    exact exampleOptCode_isConstantWeightCode
  have hU : 1 ≤ quboMaxUpperBoundFast 7 3 7 4 := by
    rw [example_quboBits_eq.1]
    norm_num
  have hrange := quboObjFastInt_twoComplement_range (n := 7) (w := 3) (M := 7) (d := 4)
    (by decide) (by omega) (by omega)
    (by rw [example_reducedCombNumVars_eq]; omega) (by omega) hU
  exact ⟨hmin, hmem, hcode, hrange⟩

end NonVacuityWitnesses

end Papers.arxiv_2211_04637
