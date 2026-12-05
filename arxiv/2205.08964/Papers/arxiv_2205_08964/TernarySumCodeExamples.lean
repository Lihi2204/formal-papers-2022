module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ying Zhao, "Skew constacyclic codes over a class of finite commutative semisimple rings",
arXiv:2205.08964 (v1, 2022), https://arxiv.org/abs/2205.08964.
Original paper copyright (c) 2022 Ying Zhao, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2205_08964.OptimalCodeExamples

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Ternary Optimal Plotkin-Image and `Ψ`-Sum Code Examples (Section 5)

Formalization of Examples 5.5, 5.8, 5.9, and 5.10 in Section 5 (`Image.tex`, lines 138–163,
252–264, 266–281, and 283–297) of Ying Zhao's *"Skew constacyclic codes over a class of finite
commutative semisimple rings"* (`arXiv:2205.08964v1`).

## Main declarations

- **Example 5.5 (`Image.tex`, Section 5.1, lines 138–163)**:
  `Papers.arxiv_2205_08964.ex3g₁Vec`, `Papers.arxiv_2205_08964.ex3g₂Vec`,
  `Papers.arxiv_2205_08964.ex3g₁`, `Papers.arxiv_2205_08964.ex3g₂`,
  `Papers.arxiv_2205_08964.ex3GenMatrix`, `Papers.arxiv_2205_08964.ex3_poly_factorization`,
  `Papers.arxiv_2205_08964.ex3_component_params`,
  `Papers.arxiv_2205_08964.ex3_image_optimal_and_generatorMatrix` — ternary `[22, 16, 4]` optimal
  code via Plotkin `(u | u + v)` image `etaCode` of `[11, 10, 2]` cyclic and `[11, 6, 5]` negacyclic
  codes over `ZMod 3`, with explicit `16 × 22` generator matrix `ex3GenMatrix`.
- **Example 5.8 (`Image.tex`, Section 5.2, lines 252–264)**:
  `Papers.arxiv_2205_08964.ex4g₁Vec`, `Papers.arxiv_2205_08964.ex4g₂Vec`,
  `Papers.arxiv_2205_08964.ex4g₁`, `Papers.arxiv_2205_08964.ex4g₂`,
  `Papers.arxiv_2205_08964.ex4GenMatrix`, `Papers.arxiv_2205_08964.ex4_poly_factorization`,
  `Papers.arxiv_2205_08964.ex4_component_params`,
  `Papers.arxiv_2205_08964.ex4_image_optimal_and_generatorMatrix` — ternary `[8, 6, 2]` optimal
  code via `psiCode` sum of `[8, 2, 6]` cyclic and `[8, 4, 3]` negacyclic codes over `ZMod 3`,
  with explicit `6 × 8` generator matrix `ex4GenMatrix`.
- **Example 5.9 (`Image.tex`, Section 5.2, lines 266–281)**:
  `Papers.arxiv_2205_08964.ex5g₁Vec`, `Papers.arxiv_2205_08964.ex5g₂Vec`,
  `Papers.arxiv_2205_08964.ex5g₁`, `Papers.arxiv_2205_08964.ex5g₂`,
  `Papers.arxiv_2205_08964.ex5GenMatrix`, `Papers.arxiv_2205_08964.ex5_poly_factorization`,
  `Papers.arxiv_2205_08964.ex5_component_params`,
  `Papers.arxiv_2205_08964.ex5_image_optimal_and_generatorMatrix` — ternary `[10, 9, 2]` optimal
  code via `psiCode` sum of `[10, 1, 10]` cyclic and `[10, 8, 2]` negacyclic codes over `ZMod 3`,
  with explicit `9 × 10` generator matrix `ex5GenMatrix`.
- **Example 5.10 (`Image.tex`, Section 5.2, lines 283–297)**:
  `Papers.arxiv_2205_08964.ex6g₁Vec`, `Papers.arxiv_2205_08964.ex6g₂Vec`,
  `Papers.arxiv_2205_08964.ex6g₁`, `Papers.arxiv_2205_08964.ex6g₂`,
  `Papers.arxiv_2205_08964.ex6GenMatrix`, `Papers.arxiv_2205_08964.ex6_poly_factorization`,
  `Papers.arxiv_2205_08964.ex6_component_params`,
  `Papers.arxiv_2205_08964.ex6_image_optimal_and_generatorMatrix` — ternary `[12, 8, 3]` optimal
  code via `psiCode` sum of `[12, 4, 4]` cyclic and `[12, 4, 6]` negacyclic codes over `ZMod 3`,
  with explicit `8 × 12` generator matrix `ex6GenMatrix`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_08964

open Finset Matrix Polynomial TauCeti

private lemma codewordToPoly_apply {d : ℕ} (c : Fin d → ZMod 3) :
    codewordToPoly c = ∑ j : Fin d, Polynomial.monomial j.1 (c j) :=
  rfl

private lemma poly_three_eq_zero : (3 : Polynomial (ZMod 3)) = 0 := by
  rw [← map_ofNat Polynomial.C 3, show (3 : ZMod 3) = 0 from rfl, map_zero]

private theorem psiCode_sysGen_data {k r r₁ r₂ : ℕ}
    (hk_pos : 0 < k)
    (hk₁ : (k + r - r₁) + r₁ = k + r)
    (hk₂ : (k + r - r₂) + r₂ = k + r)
    (hk_sum : (k + r - r₁) + (k + r - r₂) = k)
    (g₁Vec : Fin (r₁ + 1) → ZMod 3) (g₂Vec : Fin (r₂ + 1) → ZMod 3)
    (hg₁_dvd : codewordToPoly g₁Vec ∣ (Polynomial.X ^ (k + r) - 1 : Polynomial (ZMod 3)))
    (hg₂_dvd : codewordToPoly g₂Vec ∣
      (Polynomial.X ^ (k + r) - Polynomial.C (-1 : ZMod 3)))
    (hg₁_deg : (codewordToPoly g₁Vec).natDegree = r₁)
    (hg₂_deg : (codewordToPoly g₂Vec).natDegree = r₂)
    (hg₁0 : g₁Vec 0 ≠ 0) (hg₂0 : g₂Vec 0 ≠ 0)
    (P : Matrix (Fin k) (Fin r) (ZMod 3))
    (Q₁ : Matrix (Fin k) (Fin (k + r - r₁)) (ZMod 3))
    (Q₂ : Matrix (Fin k) (Fin (k + r - r₂)) (ZMod 3))
    (hsum : sysGenMatrix P =
      Q₁ * polyToeplitzMatrix hk₁ g₁Vec + Q₂ * polyToeplitzMatrix hk₂ g₂Vec) :
    let C₁ : LinearCode (ZMod 3) (Fin (k + r)) :=
      cyclicCodeOfGenPoly (k + r) (codewordToPoly g₁Vec)
    let C₂ : LinearCode (ZMod 3) (Fin (k + r)) :=
      cyclicCodeOfGenPoly (k + r) (codewordToPoly g₂Vec)
    let C := psiCode (ZMod 3) (assembleCode ![C₁, C₂])
    Module.finrank (ZMod 3) C = k ∧
      C ≠ ⊥ ∧
      C.IsGeneratorMatrix (sysGenMatrix P) ∧
      (sysGenMatrix P).generatedBy = C ∧
      C.IsParityCheckMatrix (sysCheckMatrix P) := by
  intro C₁ C₂ C
  have hn : 0 < k + r := Nat.add_pos_left hk_pos r
  have hnz : NeZero (k + r) := ⟨Nat.ne_of_gt hn⟩
  have h1 := polyCode_finrank_and_isGeneratorMatrix hk₁ hn (1 : ZMod 3) g₁Vec
    (by simpa using hg₁_dvd) hg₁_deg hg₁0
  have h2 := polyCode_finrank_and_isGeneratorMatrix hk₂ hn (-1 : ZMod 3) g₂Vec
    hg₂_dvd hg₂_deg hg₂0
  have hchar : ringChar (ZMod 3) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    decide
  have hg₂_plus : codewordToPoly g₂Vec ∣ (Polynomial.X ^ (k + r) + 1 : Polynomial (ZMod 3)) := by
    simpa [sub_eq_add_neg] using hg₂_dvd
  have hdim_le : Module.finrank (ZMod 3) C₁ + Module.finrank (ZMod 3) C₂ ≤ k + r := by
    change Module.finrank (ZMod 3) (cyclicCodeOfGenPoly (k + r) (codewordToPoly g₁Vec)) +
      Module.finrank (ZMod 3) (cyclicCodeOfGenPoly (k + r) (codewordToPoly g₂Vec)) ≤ k + r
    rw [h1.1, h2.1, hk_sum]
    exact Nat.le_add_right k r
  have hdim : Module.finrank (ZMod 3) C = k := by
    have hfin := finrank_psiCode_cyclic_negacyclic hchar hg₁_dvd hg₂_plus hdim_le
    dsimp only [C₁, C₂, C] at hfin ⊢
    rw [hfin, h1.1, h2.1, hk_sum]
  have hC_eq : C = C₁ ⊔ C₂ := psiCode_assembleCode_two C₁ C₂
  have hdim_sup : Module.finrank (ZMod 3) (C₁ ⊔ C₂ : LinearCode (ZMod 3) (Fin (k + r))) = k :=
    hC_eq ▸ hdim
  have hgen : C.IsGeneratorMatrix (sysGenMatrix P) :=
    hC_eq ▸ psiCode_two_isGeneratorMatrix hk₁ hk₂ g₁Vec g₂Vec h1.2.1 h2.2.1 hdim_sup
      (sysGenMatrix P) Q₁ Q₂ hsum (Fin.castAdd r) (sysGenMatrix_castAdd P)
  have hgen_eq : (sysGenMatrix P).generatedBy = C :=
    (LinearCode.isGeneratorMatrix_def (C := C) (G := sysGenMatrix P)).mp hgen
  have hne : C ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hdim; omega
  have hH : C.IsParityCheckMatrix (sysCheckMatrix P) :=
    hgen_eq ▸ sysGenMatrix_isParityCheckMatrix P
  exact ⟨hdim, hne, hgen, hgen_eq, hH⟩

/-! ### 1. Example 5.5 (`Image.tex`, lines 138–163): Ternary `[22, 16, 4]` optimal code -/

section Example3

/-- Coefficient vector of `g_1(x) = x - 1 = x + 2` over `ZMod 3`. -/
def ex3g₁Vec : Fin 2 → ZMod 3 := ![2, 1]

/-- Coefficient vector of `g_2(x) = x^5 + 2x^3 + 2x^2 + 2x + 1` over `ZMod 3`. -/
def ex3g₂Vec : Fin 6 → ZMod 3 := ![1, 2, 2, 2, 0, 1]

/-- Generator polynomial `g_1(x) = x - 1` of the ternary `[11, 10, 2]` cyclic component code. -/
noncomputable def ex3g₁ : Polynomial (ZMod 3) := codewordToPoly ex3g₁Vec

/-- Generator polynomial `g_2(x) = x^5 + 2x^3 + 2x^2 + 2x + 1` of the ternary `[11, 6, 5]`
negacyclic component code. -/
noncomputable def ex3g₂ : Polynomial (ZMod 3) := codewordToPoly ex3g₂Vec

private lemma ex3g₁_eq : ex3g₁ = Polynomial.X + 2 := by
  simp only [ex3g₁, codewordToPoly_apply, Fin.sum_univ_two, ex3g₁Vec,
    ← Polynomial.C_mul_X_pow_eq_monomial]
  norm_num [Fin.isValue]
  simp only [map_ofNat]
  ring

private lemma ex3g₂_eq :
    ex3g₂ = Polynomial.X ^ 5 + 2 * Polynomial.X ^ 3 + 2 * Polynomial.X ^ 2 +
      2 * Polynomial.X + 1 := by
  simp only [ex3g₂, codewordToPoly_apply, Fin.sum_univ_six, ex3g₂Vec,
    ← Polynomial.C_mul_X_pow_eq_monomial]
  norm_num [Fin.isValue]
  simp only [map_ofNat]
  ring

/-- Explicit `16 × 22` generator matrix of the ternary `[22, 16, 4]` Plotkin-image code. -/
def ex3GenMatrix : Matrix (Fin 16) (Fin (2 * 11)) (ZMod 3) :=
  Matrix.of ![
    ![1,0,0,0,0,0,0,0,0,0,2, 0,0,0,0,0,0,1,2,2,2,2],
    ![0,1,0,0,0,0,0,0,0,0,2, 0,0,0,0,0,0,0,1,2,2,1],
    ![0,0,1,0,0,0,0,0,0,0,2, 0,0,0,0,0,0,1,2,0,1,1],
    ![0,0,0,1,0,0,0,0,0,0,2, 0,0,0,0,0,0,1,0,1,2,0],
    ![0,0,0,0,1,0,0,0,0,0,2, 0,0,0,0,0,0,2,2,1,2,1],
    ![0,0,0,0,0,1,0,0,0,0,2, 0,0,0,0,0,0,1,1,1,0,1],
    ![0,0,0,0,0,0,1,0,0,0,2, 0,0,0,0,0,0,1,0,0,0,2],
    ![0,0,0,0,0,0,0,1,0,0,2, 0,0,0,0,0,0,0,1,0,0,2],
    ![0,0,0,0,0,0,0,0,1,0,2, 0,0,0,0,0,0,0,0,1,0,2],
    ![0,0,0,0,0,0,0,0,0,1,2, 0,0,0,0,0,0,0,0,0,1,2],
    ![0,0,0,0,0,0,0,0,0,0,0, 1,0,0,0,0,0,2,1,1,1,0],
    ![0,0,0,0,0,0,0,0,0,0,0, 0,1,0,0,0,0,0,2,1,1,1],
    ![0,0,0,0,0,0,0,0,0,0,0, 0,0,1,0,0,0,2,1,0,2,1],
    ![0,0,0,0,0,0,0,0,0,0,0, 0,0,0,1,0,0,2,0,2,1,2],
    ![0,0,0,0,0,0,0,0,0,0,0, 0,0,0,0,1,0,1,1,2,1,1],
    ![0,0,0,0,0,0,0,0,0,0,0, 0,0,0,0,0,1,2,2,2,0,1]]

private def ex3Q₁ : Matrix (Fin 16) (Fin 10) (ZMod 3) :=
  Matrix.of fun i j ↦ if i.1 ≤ j.1 then (2 : ZMod 3) else 0

private def ex3Q₂ : Matrix (Fin 16) (Fin 6) (ZMod 3) :=
  Matrix.of ![
    ![2,2,1,2,2,0], ![0,2,2,1,2,2], ![0,0,2,2,1,2], ![0,0,0,2,2,1],
    ![0,0,0,0,2,2], ![0,0,0,0,0,2], ![0,0,0,0,0,0], ![0,0,0,0,0,0],
    ![0,0,0,0,0,0], ![0,0,0,0,0,0], ![1,1,2,1,1,0], ![0,1,1,2,1,1],
    ![0,0,1,1,2,1], ![0,0,0,1,1,2], ![0,0,0,0,1,1], ![0,0,0,0,0,1]]

/-- Factorizations of `x^11 - 1` and `x^11 + 1` over `ZMod 3`. -/
theorem ex3_poly_factorization :
    (Polynomial.X ^ 11 - 1 : Polynomial (ZMod 3)) =
      (Polynomial.X + 2) *
        (Polynomial.X ^ 5 + 2 * Polynomial.X ^ 3 + Polynomial.X ^ 2 +
          2 * Polynomial.X + 2) *
        (Polynomial.X ^ 5 + Polynomial.X ^ 4 + 2 * Polynomial.X ^ 3 +
          Polynomial.X ^ 2 + 2) ∧
    (Polynomial.X ^ 11 + 1 : Polynomial (ZMod 3)) =
      (Polynomial.X + 1) *
        (Polynomial.X ^ 5 + 2 * Polynomial.X ^ 3 + 2 * Polynomial.X ^ 2 +
          2 * Polynomial.X + 1) *
        (Polynomial.X ^ 5 + 2 * Polynomial.X ^ 4 + 2 * Polynomial.X ^ 3 +
          2 * Polynomial.X ^ 2 + 1) := by
  constructor
  · calc
      (Polynomial.X ^ 11 - 1 : Polynomial (ZMod 3))
          = (Polynomial.X + 2) *
              (Polynomial.X ^ 5 + 2 * Polynomial.X ^ 3 + Polynomial.X ^ 2 +
                2 * Polynomial.X + 2) *
              (Polynomial.X ^ 5 + Polynomial.X ^ 4 + 2 * Polynomial.X ^ 3 +
                Polynomial.X ^ 2 + 2) +
            (3 : Polynomial (ZMod 3)) *
              (-3 - 4 * Polynomial.X - 4 * Polynomial.X ^ 2 - 8 * Polynomial.X ^ 3 -
                8 * Polynomial.X ^ 4 - 9 * Polynomial.X ^ 5 - 8 * Polynomial.X ^ 6 -
                5 * Polynomial.X ^ 7 - 4 * Polynomial.X ^ 8 - 2 * Polynomial.X ^ 9 -
                Polynomial.X ^ 10) := by ring
      _ = _ := by rw [poly_three_eq_zero, zero_mul, add_zero]
  · calc
      (Polynomial.X ^ 11 + 1 : Polynomial (ZMod 3))
          = (Polynomial.X + 1) *
              (Polynomial.X ^ 5 + 2 * Polynomial.X ^ 3 + 2 * Polynomial.X ^ 2 +
                2 * Polynomial.X + 1) *
              (Polynomial.X ^ 5 + 2 * Polynomial.X ^ 4 + 2 * Polynomial.X ^ 3 +
                2 * Polynomial.X ^ 2 + 1) +
            (3 : Polynomial (ZMod 3)) *
              (-Polynomial.X - 2 * Polynomial.X ^ 2 - 4 * Polynomial.X ^ 3 -
                6 * Polynomial.X ^ 4 - 8 * Polynomial.X ^ 5 - 8 * Polynomial.X ^ 6 -
                6 * Polynomial.X ^ 7 - 4 * Polynomial.X ^ 8 - 2 * Polynomial.X ^ 9 -
                Polynomial.X ^ 10) := by ring
      _ = _ := by rw [poly_three_eq_zero, zero_mul, add_zero]

private lemma ex3g₁_dvd : ex3g₁ ∣ (Polynomial.X ^ 11 - 1 : Polynomial (ZMod 3)) := by
  rw [ex3g₁_eq, ex3_poly_factorization.1]
  simp only [mul_assoc]
  exact dvd_mul_right _ _

private lemma ex3g₂_dvd : ex3g₂ ∣ (Polynomial.X ^ 11 - Polynomial.C (-1 : ZMod 3)) := by
  rw [ex3g₂_eq, map_neg, map_one, sub_neg_eq_add, ex3_poly_factorization.2]
  exact ⟨(Polynomial.X + 1) *
    (Polynomial.X ^ 5 + 2 * Polynomial.X ^ 4 + 2 * Polynomial.X ^ 3 +
      2 * Polynomial.X ^ 2 + 1), by ring⟩

private lemma ex3g₁_natDegree : ex3g₁.natDegree = 1 := by
  rw [ex3g₁_eq]
  compute_degree!

private lemma ex3g₂_natDegree : ex3g₂.natDegree = 5 := by
  rw [ex3g₂_eq]
  compute_degree!

private lemma ex3_wt_lead_one (d : Fin 5 → ZMod 3) :
    5 ≤ hammingNorm
      (Fin.cons (1 : ZMod 3) d ᵥ* polyToeplitzMatrix (by decide : 6 + 5 = 11) ex3g₂Vec) := by
  rw [← Fin.cons_self_tail d]
  generalize d 0 = d0, Fin.tail d = dt
  fin_cases d0
  all_goals
    rw [← Fin.cons_self_tail dt]
    generalize dt 0 = d1, Fin.tail dt = dtt
    fin_cases d1 <;> revert dtt <;> decide

private lemma ex3_wt_lead_zero (d : Fin 5 → ZMod 3) (hd : d ≠ 0) :
    5 ≤ hammingNorm
      (Fin.cons (0 : ZMod 3) d ᵥ* polyToeplitzMatrix (by decide : 6 + 5 = 11) ex3g₂Vec) := by
  let G5 : Matrix (Fin 5) (Fin 11) (ZMod 3) :=
    Matrix.of fun i j ↦ polyToeplitzMatrix (by decide : 6 + 5 = 11) ex3g₂Vec i.succ j
  have heq : ∀ v : Fin 5 → ZMod 3,
      Fin.cons (0 : ZMod 3) v ᵥ* polyToeplitzMatrix (by decide : 6 + 5 = 11) ex3g₂Vec =
        v ᵥ* G5 := fun v ↦ by
    ext j
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_succ, G5]
  rw [heq d]
  exact le_hammingNorm_vecMul_succ_zmod3 G5 (by decide) (by decide) d hd

/-- Component parameters `[11, 10, 2]` and `[11, 6, 5]` of the cyclic and negacyclic codes
generated by `ex3g₁` and `ex3g₂` over `ZMod 3`. -/
theorem ex3_component_params :
    let C₁ : LinearCode (ZMod 3) (Fin 11) := cyclicCodeOfGenPoly 11 ex3g₁
    let C₂ : LinearCode (ZMod 3) (Fin 11) := cyclicCodeOfGenPoly 11 ex3g₂
    IsCyclicCode C₁ ∧
      Module.finrank (ZMod 3) C₁ = 10 ∧
      (C₁ : Set (Fin 11 → ZMod 3)).hammingMinDist = 2 ∧
    IsConstacyclicCode (-1 : (ZMod 3)ˣ) C₂ ∧
      Module.finrank (ZMod 3) C₂ = 6 ∧
      (C₂ : Set (Fin 11 → ZMod 3)).hammingMinDist = 5 := by
  intro C₁ C₂
  have h1 := polyCode_params_eq_two_of_check
    (by decide : 10 + 1 = 11) (by decide) (by decide) (1 : ZMod 3) ex3g₁Vec
    (by simpa [ex3g₁] using ex3g₁_dvd) ex3g₁_natDegree (by decide)
    (Matrix.of ![![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]]) ![0]
    (by decide) (by decide) (by decide) (by decide) (by decide)
  change Module.finrank (ZMod 3) C₁ = 10 ∧
      (C₁ : Set (Fin 11 → ZMod 3)).hammingMinDist = 2 ∧
      (polyToeplitzMatrix (by decide : 10 + 1 = 11) ex3g₁Vec).generatedBy ≤ C₁ at h1
  have h2_wt : ∀ c : Fin 6 → ZMod 3, c ≠ 0 →
      5 ≤ hammingNorm (c ᵥ* polyToeplitzMatrix (by decide : 6 + 5 = 11) ex3g₂Vec) :=
    le_hammingNorm_vecMul_succ_zmod3 _ ex3_wt_lead_one ex3_wt_lead_zero
  have h2 := polyCode_params_of_vecMul
    (by decide : 6 + 5 = 11) (by decide) (-1 : ZMod 3) ex3g₂Vec
    ex3g₂_dvd ex3g₂_natDegree (by decide)
    h2_wt ![1, 0, 0, 0, 0, 0] (by decide) (by decide)
  change Module.finrank (ZMod 3) C₂ = 6 ∧
      (C₂ : Set (Fin 11 → ZMod 3)).hammingMinDist = 5 ∧
      (polyToeplitzMatrix (by decide : 6 + 5 = 11) ex3g₂Vec).generatedBy ≤ C₂ at h2
  refine ⟨isCyclicCode_cyclicCodeOfGenPoly ex3g₁_dvd, h1.1, h1.2.1,
    isConstacyclicCode_cyclicCodeOfGenPoly ex3g₂_dvd, h2.1, h2.2.1⟩

/-- Ternary `[22, 16, 4]` optimal code `η_M(C_1 e_1 + C_2 e_2)` and its explicit generator matrix
`ex3GenMatrix`. -/
theorem ex3_image_optimal_and_generatorMatrix :
    let C₁ : LinearCode (ZMod 3) (Fin 11) := cyclicCodeOfGenPoly 11 ex3g₁
    let C₂ : LinearCode (ZMod 3) (Fin 11) := cyclicCodeOfGenPoly 11 ex3g₂
    let M : Matrix (Fin 2) (Fin 2) (ZMod 3) := Matrix.of ![![1, 1], ![0, 1]]
    let C := etaCode (ZMod 3) M (assembleCode ![C₁, C₂])
    Module.finrank (ZMod 3) C = 16 ∧
      (C : Set (Fin (2 * 11) → ZMod 3)).hammingMinDist = 4 ∧
      IsOptimalLinearCode (ZMod 3) (2 * 11) 16 4 ∧
      C.IsGeneratorMatrix ex3GenMatrix := by
  intro C₁ C₂ M C
  have hcomp := ex3_component_params
  change IsCyclicCode C₁ ∧ Module.finrank (ZMod 3) C₁ = 10 ∧
      (C₁ : Set (Fin 11 → ZMod 3)).hammingMinDist = 2 ∧
    IsConstacyclicCode (-1 : (ZMod 3)ˣ) C₂ ∧ Module.finrank (ZMod 3) C₂ = 6 ∧
      (C₂ : Set (Fin 11 → ZMod 3)).hammingMinDist = 5 at hcomp
  have hC_eq : C = plotkinSumCode C₁ C₂ := etaCode_plotkinMatrix_eq_plotkinSumCode C₁ C₂
  have hc0 : componentCode (assembleCode ![C₁, C₂]) 0 = C₁ :=
    congrFun (componentCode_assembleCode ![C₁, C₂]) 0
  have hc1 : componentCode (assembleCode ![C₁, C₂]) 1 = C₂ :=
    congrFun (componentCode_assembleCode ![C₁, C₂]) 1
  have hdim : Module.finrank (ZMod 3) C = 16 := by
    rw [finrank_etaCode_of_isUnit _ (isUnit_plotkinMatrix (ZMod 3)), Fin.sum_univ_two, hc0, hc1,
      hcomp.2.1, hcomp.2.2.2.2.1]
  have hne2 : C₂ ≠ ⊥ := fun h ↦ by have := hcomp.2.2.2.2.1; rw [h, finrank_bot] at this; omega
  have hd_ge : 4 ≤ (C : Set (Fin (2 * 11) → ZMod 3)).hammingMinDist := by
    rw [hC_eq]
    have hplot := le_hammingMinDist_plotkinSumCode (C₁ := C₁) hne2
    rw [hcomp.2.2.1, hcomp.2.2.2.2.2] at hplot
    exact le_trans (by decide : 4 ≤ min (2 * 2) 5) hplot
  let T₁ := polyToeplitzMatrix (by decide : 10 + 1 = 11) ex3g₁Vec
  let T₂ := polyToeplitzMatrix (by decide : 6 + 5 = 11) ex3g₂Vec
  have h1 := polyCode_finrank_and_isGeneratorMatrix
    (by decide : 10 + 1 = 11) (by decide) (1 : ZMod 3) ex3g₁Vec
    (by simpa [ex3g₁] using ex3g₁_dvd) ex3g₁_natDegree (by decide)
  have h2 := polyCode_finrank_and_isGeneratorMatrix
    (by decide : 6 + 5 = 11) (by decide) (-1 : ZMod 3) ex3g₂Vec
    ex3g₂_dvd ex3g₂_natDegree (by decide)
  have hT₁_le : T₁.generatedBy ≤ C₁ := h1.2.1
  have hT₂_le : T₂.generatedBy ≤ C₂ := h2.2.1
  have hleft : ∀ i : Fin 16, ∀ j : Fin 11,
      ex3GenMatrix i ⟨j.1, by omega⟩ = (ex3Q₁ * T₁) i j := by decide
  have hright : ∀ i : Fin 16, ∀ j : Fin 11,
      ex3GenMatrix i ⟨11 + j.1, by omega⟩ - ex3GenMatrix i ⟨j.1, by omega⟩ = (ex3Q₂ * T₂) i j := by
    decide
  let pivs : Fin 16 → Fin (2 * 11) := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16]
  have hpiv : ∀ i j : Fin 16, ex3GenMatrix i (pivs j) = if i = j then 1 else 0 := by
    intro i
    fin_cases i <;> decide
  have hdim_plot : Module.finrank (ZMod 3) (plotkinSumCode C₁ C₂) = 16 := hC_eq ▸ hdim
  have hgen : C.IsGeneratorMatrix ex3GenMatrix :=
    hC_eq ▸ plotkinSumCode_isGeneratorMatrix (by decide : (11 - 1) + 1 = 11)
      (by decide : (11 - 5) + 5 = 11) ex3g₁Vec ex3g₂Vec hT₁_le hT₂_le hdim_plot
      ex3GenMatrix ex3Q₁ ex3Q₂ hleft hright pivs hpiv
  have hgen_eq : ex3GenMatrix.generatedBy = C :=
    (LinearCode.isGeneratorMatrix_def (C := C) (G := ex3GenMatrix)).mp hgen
  have hd_le : (C : Set (Fin (2 * 11) → ZMod 3)).hammingMinDist ≤ 4 :=
    (Set.hammingMinDist_le_hammingNorm C.zero_mem
      (hgen_eq ▸ Matrix.row_mem_generatedBy ex3GenMatrix 6)
      (by decide : (ex3GenMatrix.row 6 : Fin (2 * 11) → ZMod 3) ≠ 0)).trans_eq
      (by decide : hammingNorm (ex3GenMatrix.row 6) = 4)
  have hd : (C : Set (Fin (2 * 11) → ZMod 3)).hammingMinDist = 4 := le_antisymm hd_le hd_ge
  have hsp :
      Nat.card (ZMod 3) ^ (2 * 11 - 16) < hammingBallVolume (Nat.card (ZMod 3)) (2 * 11) 2 := by
    rw [Nat.card_zmod, hammingBallVolume_two]
    decide
  exact ⟨hdim, hd, isOptimalLinearCode_of_spherePacking (by decide) C hdim hd hsp, hgen⟩

end Example3

/-! ### 2. Example 5.8 (`Image.tex`, lines 252–264): Ternary `[8, 6, 2]` optimal code -/

section Example4

/-- Coefficient vector of `g_1(x) = x^6 + 2x^5 + 2x^4 + 2x^2 + x + 1`. -/
def ex4g₁Vec : Fin 7 → ZMod 3 := ![1, 1, 2, 0, 2, 2, 1]

/-- Coefficient vector of `g_2(x) = x^4 + 2x^2 + 2`. -/
def ex4g₂Vec : Fin 5 → ZMod 3 := ![2, 0, 2, 0, 1]

/-- Generator polynomial `g_1(x) = (x+1)(x+2)(x^2+1)(x^2+2x+2)` of the ternary `[8, 2, 6]`
cyclic component code. -/
noncomputable def ex4g₁ : Polynomial (ZMod 3) := codewordToPoly ex4g₁Vec

/-- Generator polynomial `g_2(x) = x^4 + 2x^2 + 2` of the ternary `[8, 4, 3]` negacyclic
component code. -/
noncomputable def ex4g₂ : Polynomial (ZMod 3) := codewordToPoly ex4g₂Vec

private lemma ex4g₁_eq :
    ex4g₁ = Polynomial.X ^ 6 + 2 * Polynomial.X ^ 5 + 2 * Polynomial.X ^ 4 +
      2 * Polynomial.X ^ 2 + Polynomial.X + 1 := by
  simp only [ex4g₁, codewordToPoly_apply, Fin.sum_univ_seven, ex4g₁Vec,
    ← Polynomial.C_mul_X_pow_eq_monomial]
  norm_num [Fin.isValue]
  simp only [map_ofNat]
  ring

private lemma ex4g₂_eq :
    ex4g₂ = Polynomial.X ^ 4 + 2 * Polynomial.X ^ 2 + 2 := by
  simp only [ex4g₂, codewordToPoly_apply, Fin.sum_univ_five, ex4g₂Vec,
    ← Polynomial.C_mul_X_pow_eq_monomial]
  norm_num [Fin.isValue]
  simp only [map_ofNat]
  ring

/-- Parity-check block of `ex4GenMatrix`. -/
def ex4ParityBlock : Matrix (Fin 6) (Fin 2) (ZMod 3) :=
  Matrix.of ![![2, 2], ![2, 1], ![0, 2], ![2, 2], ![2, 1], ![1, 0]]

/-- Explicit `6 × 8` generator matrix of the ternary `[8, 6, 2]` `Ψ`-sum code. -/
def ex4GenMatrix : Matrix (Fin 6) (Fin 8) (ZMod 3) :=
  sysGenMatrix ex4ParityBlock

private def ex4Q₁ : Matrix (Fin 6) (Fin 2) (ZMod 3) :=
  Matrix.of ![![2, 2], ![1, 2], ![2, 2], ![1, 2], ![1, 1], ![2, 1]]

private def ex4Q₂ : Matrix (Fin 6) (Fin 4) (ZMod 3) :=
  Matrix.of ![
    ![1, 1, 2, 0], ![1, 2, 0, 2], ![2, 1, 0, 0],
    ![1, 0, 0, 0], ![1, 2, 2, 0], ![2, 0, 0, 2]]

/-- Factorizations of `x^8 - 1` and `x^8 + 1` over `ZMod 3`. -/
theorem ex4_poly_factorization :
    (Polynomial.X ^ 8 - 1 : Polynomial (ZMod 3)) =
      (Polynomial.X + 1) * (Polynomial.X + 2) * (Polynomial.X ^ 2 + 1) *
        (Polynomial.X ^ 2 + Polynomial.X + 2) * (Polynomial.X ^ 2 + 2 * Polynomial.X + 2) ∧
    (Polynomial.X ^ 8 + 1 : Polynomial (ZMod 3)) =
      (Polynomial.X ^ 4 + Polynomial.X ^ 2 + 2) *
        (Polynomial.X ^ 4 + 2 * Polynomial.X ^ 2 + 2) := by
  constructor
  · calc
      (Polynomial.X ^ 8 - 1 : Polynomial (ZMod 3))
          = (Polynomial.X + 1) * (Polynomial.X + 2) * (Polynomial.X ^ 2 + 1) *
              (Polynomial.X ^ 2 + Polynomial.X + 2) *
              (Polynomial.X ^ 2 + 2 * Polynomial.X + 2) +
            (3 : Polynomial (ZMod 3)) *
              (-3 - 8 * Polynomial.X - 14 * Polynomial.X ^ 2 - 18 * Polynomial.X ^ 3 -
                17 * Polynomial.X ^ 4 - 12 * Polynomial.X ^ 5 - 6 * Polynomial.X ^ 6 -
                2 * Polynomial.X ^ 7) := by ring
      _ = _ := by rw [poly_three_eq_zero, zero_mul, add_zero]
  · calc
      (Polynomial.X ^ 8 + 1 : Polynomial (ZMod 3))
          = (Polynomial.X ^ 4 + Polynomial.X ^ 2 + 2) *
              (Polynomial.X ^ 4 + 2 * Polynomial.X ^ 2 + 2) +
            (3 : Polynomial (ZMod 3)) *
              (-1 - 2 * Polynomial.X ^ 2 - 2 * Polynomial.X ^ 4 - Polynomial.X ^ 6) := by ring
      _ = _ := by rw [poly_three_eq_zero, zero_mul, add_zero]

private lemma ex4g₁_prod_eq :
    ex4g₁ = (Polynomial.X + 1) * (Polynomial.X + 2) * (Polynomial.X ^ 2 + 1) *
      (Polynomial.X ^ 2 + 2 * Polynomial.X + 2) := by
  calc
    ex4g₁ = Polynomial.X ^ 6 + 2 * Polynomial.X ^ 5 + 2 * Polynomial.X ^ 4 +
        2 * Polynomial.X ^ 2 + Polynomial.X + 1 := ex4g₁_eq
    _ = (Polynomial.X + 1) * (Polynomial.X + 2) * (Polynomial.X ^ 2 + 1) *
          (Polynomial.X ^ 2 + 2 * Polynomial.X + 2) +
        (3 : Polynomial (ZMod 3)) *
          (-1 - 3 * Polynomial.X - 4 * Polynomial.X ^ 2 - 5 * Polynomial.X ^ 3 -
            3 * Polynomial.X ^ 4 - Polynomial.X ^ 5) := by ring
    _ = _ := by rw [poly_three_eq_zero, zero_mul, add_zero]

private lemma ex4g₁_dvd : ex4g₁ ∣ (Polynomial.X ^ 8 - 1 : Polynomial (ZMod 3)) := by
  rw [ex4g₁_prod_eq, ex4_poly_factorization.1]
  exact ⟨Polynomial.X ^ 2 + Polynomial.X + 2, by ring⟩

private lemma ex4g₂_dvd : ex4g₂ ∣ (Polynomial.X ^ 8 - Polynomial.C (-1 : ZMod 3)) := by
  rw [ex4g₂_eq, map_neg, map_one, sub_neg_eq_add, ex4_poly_factorization.2]
  exact dvd_mul_left _ _

private lemma ex4g₁_natDegree : ex4g₁.natDegree = 6 := by
  rw [ex4g₁_eq]
  compute_degree!

private lemma ex4g₂_natDegree : ex4g₂.natDegree = 4 := by
  rw [ex4g₂_eq]
  compute_degree!

/-- Component parameters `[8, 2, 6]` and `[8, 4, 3]` of the cyclic and negacyclic codes
generated by `ex4g₁` and `ex4g₂` over `ZMod 3`. -/
theorem ex4_component_params :
    let C₁ : LinearCode (ZMod 3) (Fin 8) := cyclicCodeOfGenPoly 8 ex4g₁
    let C₂ : LinearCode (ZMod 3) (Fin 8) := cyclicCodeOfGenPoly 8 ex4g₂
    IsCyclicCode C₁ ∧
      Module.finrank (ZMod 3) C₁ = 2 ∧
      (C₁ : Set (Fin 8 → ZMod 3)).hammingMinDist = 6 ∧
    IsConstacyclicCode (-1 : (ZMod 3)ˣ) C₂ ∧
      Module.finrank (ZMod 3) C₂ = 4 ∧
      (C₂ : Set (Fin 8 → ZMod 3)).hammingMinDist = 3 := by
  intro C₁ C₂
  have h1 := polyCode_params_of_vecMul (d := 6)
    (by decide : 2 + 6 = 8) (by decide) (1 : ZMod 3) ex4g₁Vec
    (by simpa [ex4g₁] using ex4g₁_dvd) ex4g₁_natDegree (by decide)
    (by decide) ![1, 0] (by decide) (by decide)
  change Module.finrank (ZMod 3) C₁ = 2 ∧
      (C₁ : Set (Fin 8 → ZMod 3)).hammingMinDist = 6 ∧
      (polyToeplitzMatrix (by decide : 2 + 6 = 8) ex4g₁Vec).generatedBy ≤ C₁ at h1
  have h2 := polyCode_params_of_vecMul (d := 3)
    (by decide : 4 + 4 = 8) (by decide) (-1 : ZMod 3) ex4g₂Vec
    ex4g₂_dvd ex4g₂_natDegree (by decide)
    (by decide) ![1, 0, 0, 0] (by decide) (by decide)
  change Module.finrank (ZMod 3) C₂ = 4 ∧
      (C₂ : Set (Fin 8 → ZMod 3)).hammingMinDist = 3 ∧
      (polyToeplitzMatrix (by decide : 4 + 4 = 8) ex4g₂Vec).generatedBy ≤ C₂ at h2
  refine ⟨isCyclicCode_cyclicCodeOfGenPoly ex4g₁_dvd, h1.1, h1.2.1,
    isConstacyclicCode_cyclicCodeOfGenPoly ex4g₂_dvd, h2.1, h2.2.1⟩

/-- Ternary `[8, 6, 2]` optimal code `Ψ(C_1 e_1 + C_2 e_2) = C_1 + C_2` and its explicit
generator matrix `ex4GenMatrix`. -/
theorem ex4_image_optimal_and_generatorMatrix :
    let C₁ : LinearCode (ZMod 3) (Fin 8) := cyclicCodeOfGenPoly 8 ex4g₁
    let C₂ : LinearCode (ZMod 3) (Fin 8) := cyclicCodeOfGenPoly 8 ex4g₂
    let C := psiCode (ZMod 3) (assembleCode ![C₁, C₂])
    Module.finrank (ZMod 3) C = 6 ∧
      (C : Set (Fin 8 → ZMod 3)).hammingMinDist = 2 ∧
      IsOptimalLinearCode (ZMod 3) 8 6 2 ∧
      C.IsGeneratorMatrix ex4GenMatrix := by
  intro C₁ C₂ C
  obtain ⟨hdim, hne, hgen, hgen_eq, hH⟩ :=
    psiCode_sysGen_data (k := 6) (r := 2) (r₁ := 6) (r₂ := 4)
      (by decide) (by decide) (by decide) (by decide)
      ex4g₁Vec ex4g₂Vec ex4g₁_dvd ex4g₂_dvd ex4g₁_natDegree ex4g₂_natDegree
      (by decide) (by decide) ex4ParityBlock ex4Q₁ ex4Q₂ (by decide)
  have hd_ge : 2 ≤ (C : Set (Fin 8 → ZMod 3)).hammingMinDist :=
    two_le_hammingMinDist_of_col_ne_zero hne hH (by decide)
  have hd_le : (C : Set (Fin 8 → ZMod 3)).hammingMinDist ≤ 2 :=
    (Set.hammingMinDist_le_hammingNorm C.zero_mem
      (hgen_eq.le (Matrix.row_mem_generatedBy ex4GenMatrix 2))
      (by decide : (ex4GenMatrix.row 2 : Fin 8 → ZMod 3) ≠ 0)).trans_eq
      (by decide : hammingNorm (ex4GenMatrix.row 2) = 2)
  have hd : (C : Set (Fin 8 → ZMod 3)).hammingMinDist = 2 := le_antisymm hd_le hd_ge
  have hsp :
      Nat.card (ZMod 3) ^ (8 - 6) < hammingBallVolume (Nat.card (ZMod 3)) 8 1 := by
    rw [Nat.card_zmod, hammingBallVolume_one]
    decide
  exact ⟨hdim, hd, isOptimalLinearCode_of_spherePacking (by decide) C hdim hd hsp, hgen⟩

end Example4

/-! ### 3. Example 5.9 (`Image.tex`, lines 266–281): Ternary `[10, 9, 2]` optimal code -/

section Example5

/-- Coefficient vector of `g_1(x) = x^9 + x^8 + ... + x + 1`. -/
def ex5g₁Vec : Fin 10 → ZMod 3 := ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

/-- Coefficient vector of `g_2(x) = x^2 + 1`. -/
def ex5g₂Vec : Fin 3 → ZMod 3 := ![1, 0, 1]

/-- Generator polynomial `g_1(x)` of the ternary `[10, 1, 10]` cyclic component code. -/
noncomputable def ex5g₁ : Polynomial (ZMod 3) := codewordToPoly ex5g₁Vec

/-- Generator polynomial `g_2(x) = x^2 + 1` of the ternary `[10, 8, 2]` negacyclic component
code. -/
noncomputable def ex5g₂ : Polynomial (ZMod 3) := codewordToPoly ex5g₂Vec

private lemma ex5g₁_eq :
    ex5g₁ = Polynomial.X ^ 9 + Polynomial.X ^ 8 + Polynomial.X ^ 7 + Polynomial.X ^ 6 +
      Polynomial.X ^ 5 + Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 +
      Polynomial.X + 1 := by
  simp only [ex5g₁, codewordToPoly_apply, Fin.sum_univ_succ, ex5g₁Vec,
    ← Polynomial.C_mul_X_pow_eq_monomial]
  norm_num [Fin.isValue]
  ring

private lemma ex5g₂_eq : ex5g₂ = Polynomial.X ^ 2 + 1 := by
  simp only [ex5g₂, codewordToPoly_apply, Fin.sum_univ_three, ex5g₂Vec,
    ← Polynomial.C_mul_X_pow_eq_monomial]
  norm_num [Fin.isValue]
  ring

/-- Parity-check block of `ex5GenMatrix`. -/
def ex5ParityBlock : Matrix (Fin 9) (Fin 1) (ZMod 3) :=
  Matrix.of ![![1], ![2], ![2], ![1], ![1], ![2], ![2], ![1], ![1]]

/-- Explicit `9 × 10` generator matrix of the ternary `[10, 9, 2]` `Ψ`-sum code. -/
def ex5GenMatrix : Matrix (Fin 9) (Fin 10) (ZMod 3) :=
  sysGenMatrix ex5ParityBlock

private def ex5Q₁ : Matrix (Fin 9) (Fin 1) (ZMod 3) :=
  Matrix.of ![![1], ![0], ![2], ![0], ![1], ![0], ![2], ![0], ![1]]

private def ex5Q₂ : Matrix (Fin 9) (Fin 8) (ZMod 3) :=
  Matrix.of ![
    ![0, 2, 2, 0, 0, 2, 2, 0],
    ![0, 1, 0, 2, 0, 1, 0, 2],
    ![1, 1, 1, 0, 0, 1, 1, 0],
    ![0, 0, 0, 1, 0, 2, 0, 1],
    ![2, 2, 0, 0, 0, 2, 2, 0],
    ![0, 0, 0, 0, 0, 1, 0, 2],
    ![1, 1, 0, 0, 1, 1, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1],
    ![2, 2, 0, 0, 2, 2, 0, 0]]

/-- Factorizations of `x^10 - 1` and `x^10 + 1` over `ZMod 3`. -/
theorem ex5_poly_factorization :
    (Polynomial.X ^ 10 - 1 : Polynomial (ZMod 3)) =
      (Polynomial.X + 1) * (Polynomial.X + 2) *
        (Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1) *
        (Polynomial.X ^ 4 + 2 * Polynomial.X ^ 3 + Polynomial.X ^ 2 + 2 * Polynomial.X + 1) ∧
    (Polynomial.X ^ 10 + 1 : Polynomial (ZMod 3)) =
      (Polynomial.X ^ 2 + 1) *
        (Polynomial.X ^ 4 + Polynomial.X ^ 3 + 2 * Polynomial.X + 1) *
        (Polynomial.X ^ 4 + 2 * Polynomial.X ^ 3 + Polynomial.X + 1) :=
  ex2_poly_factorization

private lemma ex5g₁_prod_eq :
    ex5g₁ = (Polynomial.X + 1) *
      (Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1) *
      (Polynomial.X ^ 4 + 2 * Polynomial.X ^ 3 + Polynomial.X ^ 2 + 2 * Polynomial.X + 1) := by
  calc
    ex5g₁ = Polynomial.X ^ 9 + Polynomial.X ^ 8 + Polynomial.X ^ 7 + Polynomial.X ^ 6 +
        Polynomial.X ^ 5 + Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 +
        Polynomial.X + 1 := ex5g₁_eq
    _ = (Polynomial.X + 1) *
          (Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1) *
          (Polynomial.X ^ 4 + 2 * Polynomial.X ^ 3 + Polynomial.X ^ 2 + 2 * Polynomial.X + 1) +
        (3 : Polynomial (ZMod 3)) *
          (-Polynomial.X - 2 * Polynomial.X ^ 2 - 3 * Polynomial.X ^ 3 - 4 * Polynomial.X ^ 4 -
            4 * Polynomial.X ^ 5 - 3 * Polynomial.X ^ 6 - 2 * Polynomial.X ^ 7 -
            Polynomial.X ^ 8) := by ring
    _ = _ := by rw [poly_three_eq_zero, zero_mul, add_zero]

private lemma ex5g₁_dvd : ex5g₁ ∣ (Polynomial.X ^ 10 - 1 : Polynomial (ZMod 3)) := by
  rw [ex5g₁_prod_eq, ex5_poly_factorization.1]
  exact ⟨Polynomial.X + 2, by ring⟩

private lemma ex5g₂_dvd : ex5g₂ ∣ (Polynomial.X ^ 10 - Polynomial.C (-1 : ZMod 3)) := by
  rw [ex5g₂_eq, map_neg, map_one, sub_neg_eq_add, ex5_poly_factorization.2]
  simp only [mul_assoc]
  exact dvd_mul_right _ _

private lemma ex5g₁_natDegree : ex5g₁.natDegree = 9 := by
  rw [ex5g₁_eq]
  compute_degree!

private lemma ex5g₂_natDegree : ex5g₂.natDegree = 2 := by
  rw [ex5g₂_eq]
  compute_degree!

/-- Component parameters `[10, 1, 10]` and `[10, 8, 2]` of the cyclic and negacyclic codes
generated by `ex5g₁` and `ex5g₂` over `ZMod 3`. -/
theorem ex5_component_params :
    let C₁ : LinearCode (ZMod 3) (Fin 10) := cyclicCodeOfGenPoly 10 ex5g₁
    let C₂ : LinearCode (ZMod 3) (Fin 10) := cyclicCodeOfGenPoly 10 ex5g₂
    IsCyclicCode C₁ ∧
      Module.finrank (ZMod 3) C₁ = 1 ∧
      (C₁ : Set (Fin 10 → ZMod 3)).hammingMinDist = 10 ∧
    IsConstacyclicCode (-1 : (ZMod 3)ˣ) C₂ ∧
      Module.finrank (ZMod 3) C₂ = 8 ∧
      (C₂ : Set (Fin 10 → ZMod 3)).hammingMinDist = 2 := by
  intro C₁ C₂
  have h1 := polyCode_params_of_vecMul (d := 10)
    (by decide : 1 + 9 = 10) (by decide) (1 : ZMod 3) ex5g₁Vec
    (by simpa [ex5g₁] using ex5g₁_dvd) ex5g₁_natDegree (by decide)
    (by decide) ![1] (by decide) (by decide)
  change Module.finrank (ZMod 3) C₁ = 1 ∧
      (C₁ : Set (Fin 10 → ZMod 3)).hammingMinDist = 10 ∧
      (polyToeplitzMatrix (by decide : 1 + 9 = 10) ex5g₁Vec).generatedBy ≤ C₁ at h1
  have h2 := polyCode_params_eq_two_of_check
    (by decide : 8 + 2 = 10) (by decide) (by decide) (-1 : ZMod 3) ex5g₂Vec
    ex5g₂_dvd ex5g₂_natDegree (by decide)
    (Matrix.of ![![1, 0, 2, 0, 1, 0, 2, 0, 1, 0], ![0, 1, 0, 2, 0, 1, 0, 2, 0, 1]])
    ![0, 1] (by decide) (by decide) (by decide) (by decide) (by decide)
  change Module.finrank (ZMod 3) C₂ = 8 ∧
      (C₂ : Set (Fin 10 → ZMod 3)).hammingMinDist = 2 ∧
      (polyToeplitzMatrix (by decide : 8 + 2 = 10) ex5g₂Vec).generatedBy ≤ C₂ at h2
  refine ⟨isCyclicCode_cyclicCodeOfGenPoly ex5g₁_dvd, h1.1, h1.2.1,
    isConstacyclicCode_cyclicCodeOfGenPoly ex5g₂_dvd, h2.1, h2.2.1⟩

/-- Ternary `[10, 9, 2]` optimal code `Ψ(C_1 e_1 + C_2 e_2) = C_1 + C_2` and its explicit
generator matrix `ex5GenMatrix`. -/
theorem ex5_image_optimal_and_generatorMatrix :
    let C₁ : LinearCode (ZMod 3) (Fin 10) := cyclicCodeOfGenPoly 10 ex5g₁
    let C₂ : LinearCode (ZMod 3) (Fin 10) := cyclicCodeOfGenPoly 10 ex5g₂
    let C := psiCode (ZMod 3) (assembleCode ![C₁, C₂])
    Module.finrank (ZMod 3) C = 9 ∧
      (C : Set (Fin 10 → ZMod 3)).hammingMinDist = 2 ∧
      IsOptimalLinearCode (ZMod 3) 10 9 2 ∧
      C.IsGeneratorMatrix ex5GenMatrix := by
  intro C₁ C₂ C
  obtain ⟨hdim, hne, hgen, hgen_eq, hH⟩ :=
    psiCode_sysGen_data (k := 9) (r := 1) (r₁ := 9) (r₂ := 2)
      (by decide) (by decide) (by decide) (by decide)
      ex5g₁Vec ex5g₂Vec ex5g₁_dvd ex5g₂_dvd ex5g₁_natDegree ex5g₂_natDegree
      (by decide) (by decide) ex5ParityBlock ex5Q₁ ex5Q₂ (by decide)
  have hd_ge : 2 ≤ (C : Set (Fin 10 → ZMod 3)).hammingMinDist :=
    two_le_hammingMinDist_of_col_ne_zero hne hH (by decide)
  have hd_le : (C : Set (Fin 10 → ZMod 3)).hammingMinDist ≤ 2 :=
    (Set.hammingMinDist_le_hammingNorm C.zero_mem
      (hgen_eq.le (Matrix.row_mem_generatedBy ex5GenMatrix 0))
      (by decide : (ex5GenMatrix.row 0 : Fin 10 → ZMod 3) ≠ 0)).trans_eq
      (by decide : hammingNorm (ex5GenMatrix.row 0) = 2)
  have hd : (C : Set (Fin 10 → ZMod 3)).hammingMinDist = 2 := le_antisymm hd_le hd_ge
  have hopt : IsOptimalLinearCode (ZMod 3) 10 9 2 := by
    refine ⟨⟨C, hdim, hd⟩, fun D hDk ↦ ?_⟩
    by_cases hD : D = ⊥
    · simp [hD]
    · have hs := finrank_add_hammingMinDist_le_card_add_one hD
      rw [Fintype.card_fin, hDk] at hs
      omega
  exact ⟨hdim, hd, hopt, hgen⟩

end Example5

/-! ### 4. Example 5.10 (`Image.tex`, lines 283–297): Ternary `[12, 8, 3]` optimal code -/

section Example6

/-- Coefficient vector of `g_1(x) = x^8 + 2x^6 + x^2 + 2`. -/
def ex6g₁Vec : Fin 9 → ZMod 3 := ![2, 0, 1, 0, 0, 0, 2, 0, 1]

/-- Coefficient vector of `g_2(x) = x^8 + x^7 + 2x^6 + 2x^5 + 2x^4 + x^3 + 2x^2 + 2x + 1`. -/
def ex6g₂Vec : Fin 9 → ZMod 3 := ![1, 2, 2, 1, 2, 2, 2, 1, 1]

/-- Generator polynomial `g_1(x) = (x+1)(x+2)(x^2+1)^3` of the ternary `[12, 4, 4]` cyclic
component code. -/
noncomputable def ex6g₁ : Polynomial (ZMod 3) := codewordToPoly ex6g₁Vec

/-- Generator polynomial `g_2(x) = (x^2+x+2)(x^2+2x+2)^3` of the ternary `[12, 4, 6]` negacyclic
component code. -/
noncomputable def ex6g₂ : Polynomial (ZMod 3) := codewordToPoly ex6g₂Vec

private lemma ex6g₁_eq :
    ex6g₁ = Polynomial.X ^ 8 + 2 * Polynomial.X ^ 6 + Polynomial.X ^ 2 + 2 := by
  simp only [ex6g₁, codewordToPoly_apply, Fin.sum_univ_succ, ex6g₁Vec,
    ← Polynomial.C_mul_X_pow_eq_monomial]
  norm_num [Fin.isValue]
  simp only [map_ofNat]
  ring

private lemma ex6g₂_eq :
    ex6g₂ = Polynomial.X ^ 8 + Polynomial.X ^ 7 + 2 * Polynomial.X ^ 6 + 2 * Polynomial.X ^ 5 +
      2 * Polynomial.X ^ 4 + Polynomial.X ^ 3 + 2 * Polynomial.X ^ 2 +
      2 * Polynomial.X + 1 := by
  simp only [ex6g₂, codewordToPoly_apply, Fin.sum_univ_succ, ex6g₂Vec,
    ← Polynomial.C_mul_X_pow_eq_monomial]
  norm_num [Fin.isValue]
  simp only [map_ofNat]
  ring

/-- Parity-check block of `ex6GenMatrix`. -/
def ex6ParityBlock : Matrix (Fin 8) (Fin 4) (ZMod 3) :=
  Matrix.of ![
    ![2, 1, 2, 1], ![1, 1, 2, 1], ![0, 1, 1, 2], ![0, 0, 1, 1],
    ![2, 1, 2, 2], ![0, 2, 1, 2], ![0, 0, 2, 1], ![2, 1, 2, 0]]

/-- Explicit `8 × 12` generator matrix of the ternary `[12, 8, 3]` `Ψ`-sum code. -/
def ex6GenMatrix : Matrix (Fin 8) (Fin 12) (ZMod 3) :=
  sysGenMatrix ex6ParityBlock

private def ex6Q₁ : Matrix (Fin 8) (Fin 4) (ZMod 3) :=
  Matrix.of ![
    ![1, 2, 0, 1], ![1, 2, 1, 2], ![1, 1, 0, 1], ![2, 1, 0, 0],
    ![1, 1, 1, 1], ![2, 1, 0, 1], ![2, 2, 0, 0], ![1, 1, 2, 1]]

private def ex6Q₂ : Matrix (Fin 8) (Fin 4) (ZMod 3) :=
  Matrix.of ![
    ![2, 1, 2, 0], ![1, 1, 2, 2], ![1, 2, 0, 1], ![2, 0, 0, 1],
    ![1, 2, 0, 1], ![2, 0, 0, 1], ![2, 1, 1, 1], ![1, 2, 1, 2]]

/-- Factorizations of `x^12 - 1` and `x^12 + 1` over `ZMod 3`. -/
theorem ex6_poly_factorization :
    (Polynomial.X ^ 12 - 1 : Polynomial (ZMod 3)) =
      (Polynomial.X + 1) ^ 3 * (Polynomial.X + 2) ^ 3 * (Polynomial.X ^ 2 + 1) ^ 3 ∧
    (Polynomial.X ^ 12 + 1 : Polynomial (ZMod 3)) =
      (Polynomial.X ^ 2 + Polynomial.X + 2) ^ 3 *
        (Polynomial.X ^ 2 + 2 * Polynomial.X + 2) ^ 3 := by
  constructor
  · calc
      (Polynomial.X ^ 12 - 1 : Polynomial (ZMod 3))
          = (Polynomial.X + 1) ^ 3 * (Polynomial.X + 2) ^ 3 * (Polynomial.X ^ 2 + 1) ^ 3 +
            (3 : Polynomial (ZMod 3)) *
              (-3 - 12 * Polynomial.X - 30 * Polynomial.X ^ 2 - 57 * Polynomial.X ^ 3 -
                85 * Polynomial.X ^ 4 - 102 * Polynomial.X ^ 5 - 102 * Polynomial.X ^ 6 -
                84 * Polynomial.X ^ 7 - 56 * Polynomial.X ^ 8 - 30 * Polynomial.X ^ 9 -
                12 * Polynomial.X ^ 10 - 3 * Polynomial.X ^ 11) := by ring
      _ = _ := by rw [poly_three_eq_zero, zero_mul, add_zero]
  · calc
      (Polynomial.X ^ 12 + 1 : Polynomial (ZMod 3))
          = (Polynomial.X ^ 2 + Polynomial.X + 2) ^ 3 *
              (Polynomial.X ^ 2 + 2 * Polynomial.X + 2) ^ 3 +
            (3 : Polynomial (ZMod 3)) *
              (-21 - 96 * Polynomial.X - 240 * Polynomial.X ^ 2 - 408 * Polynomial.X ^ 3 -
                520 * Polynomial.X ^ 4 - 516 * Polynomial.X ^ 5 - 408 * Polynomial.X ^ 6 -
                258 * Polynomial.X ^ 7 - 130 * Polynomial.X ^ 8 - 51 * Polynomial.X ^ 9 -
                15 * Polynomial.X ^ 10 - 3 * Polynomial.X ^ 11) := by ring
      _ = _ := by rw [poly_three_eq_zero, zero_mul, add_zero]

private lemma ex6g₁_prod_eq :
    ex6g₁ = (Polynomial.X + 1) * (Polynomial.X + 2) * (Polynomial.X ^ 2 + 1) ^ 3 := by
  calc
    ex6g₁ = Polynomial.X ^ 8 + 2 * Polynomial.X ^ 6 + Polynomial.X ^ 2 + 2 := ex6g₁_eq
    _ = (Polynomial.X + 1) * (Polynomial.X + 2) * (Polynomial.X ^ 2 + 1) ^ 3 +
        (3 : Polynomial (ZMod 3)) *
          (-Polynomial.X - 2 * Polynomial.X ^ 2 - 3 * Polynomial.X ^ 3 - 3 * Polynomial.X ^ 4 -
            3 * Polynomial.X ^ 5 - Polynomial.X ^ 6 - Polynomial.X ^ 7) := by ring
    _ = _ := by rw [poly_three_eq_zero, zero_mul, add_zero]

private lemma ex6g₂_prod_eq :
    ex6g₂ = (Polynomial.X ^ 2 + Polynomial.X + 2) *
      (Polynomial.X ^ 2 + 2 * Polynomial.X + 2) ^ 3 := by
  calc
    ex6g₂ = Polynomial.X ^ 8 + Polynomial.X ^ 7 + 2 * Polynomial.X ^ 6 + 2 * Polynomial.X ^ 5 +
        2 * Polynomial.X ^ 4 + Polynomial.X ^ 3 + 2 * Polynomial.X ^ 2 +
        2 * Polynomial.X + 1 := ex6g₂_eq
    _ = (Polynomial.X ^ 2 + Polynomial.X + 2) *
          (Polynomial.X ^ 2 + 2 * Polynomial.X + 2) ^ 3 +
        (3 : Polynomial (ZMod 3)) *
          (-5 - 18 * Polynomial.X - 34 * Polynomial.X ^ 2 - 41 * Polynomial.X ^ 3 -
            34 * Polynomial.X ^ 4 - 20 * Polynomial.X ^ 5 - 8 * Polynomial.X ^ 6 -
            2 * Polynomial.X ^ 7) := by ring
    _ = _ := by rw [poly_three_eq_zero, zero_mul, add_zero]

private lemma ex6g₁_dvd : ex6g₁ ∣ (Polynomial.X ^ 12 - 1 : Polynomial (ZMod 3)) := by
  rw [ex6g₁_prod_eq, ex6_poly_factorization.1]
  exact ⟨(Polynomial.X + 1) ^ 2 * (Polynomial.X + 2) ^ 2, by ring⟩

private lemma ex6g₂_dvd : ex6g₂ ∣ (Polynomial.X ^ 12 - Polynomial.C (-1 : ZMod 3)) := by
  rw [ex6g₂_prod_eq, map_neg, map_one, sub_neg_eq_add, ex6_poly_factorization.2]
  exact ⟨(Polynomial.X ^ 2 + Polynomial.X + 2) ^ 2, by ring⟩

private lemma ex6g₁_natDegree : ex6g₁.natDegree = 8 := by
  rw [ex6g₁_eq]
  compute_degree!

private lemma ex6g₂_natDegree : ex6g₂.natDegree = 8 := by
  rw [ex6g₂_eq]
  compute_degree!

/-- Component parameters `[12, 4, 4]` and `[12, 4, 6]` of the cyclic and negacyclic codes
generated by `ex6g₁` and `ex6g₂` over `ZMod 3`. -/
theorem ex6_component_params :
    let C₁ : LinearCode (ZMod 3) (Fin 12) := cyclicCodeOfGenPoly 12 ex6g₁
    let C₂ : LinearCode (ZMod 3) (Fin 12) := cyclicCodeOfGenPoly 12 ex6g₂
    IsCyclicCode C₁ ∧
      Module.finrank (ZMod 3) C₁ = 4 ∧
      (C₁ : Set (Fin 12 → ZMod 3)).hammingMinDist = 4 ∧
    IsConstacyclicCode (-1 : (ZMod 3)ˣ) C₂ ∧
      Module.finrank (ZMod 3) C₂ = 4 ∧
      (C₂ : Set (Fin 12 → ZMod 3)).hammingMinDist = 6 := by
  intro C₁ C₂
  have h1 := polyCode_params_of_vecMul (d := 4)
    (by decide : 4 + 8 = 12) (by decide) (1 : ZMod 3) ex6g₁Vec
    (by simpa [ex6g₁] using ex6g₁_dvd) ex6g₁_natDegree (by decide)
    (by decide) ![1, 0, 0, 0] (by decide) (by decide)
  change Module.finrank (ZMod 3) C₁ = 4 ∧
      (C₁ : Set (Fin 12 → ZMod 3)).hammingMinDist = 4 ∧
      (polyToeplitzMatrix (by decide : 4 + 8 = 12) ex6g₁Vec).generatedBy ≤ C₁ at h1
  have h2 := polyCode_params_of_vecMul (d := 6)
    (by decide : 4 + 8 = 12) (by decide) (-1 : ZMod 3) ex6g₂Vec
    ex6g₂_dvd ex6g₂_natDegree (by decide)
    (by decide) ![0, 0, 1, 1] (by decide) (by decide)
  change Module.finrank (ZMod 3) C₂ = 4 ∧
      (C₂ : Set (Fin 12 → ZMod 3)).hammingMinDist = 6 ∧
      (polyToeplitzMatrix (by decide : 4 + 8 = 12) ex6g₂Vec).generatedBy ≤ C₂ at h2
  refine ⟨isCyclicCode_cyclicCodeOfGenPoly ex6g₁_dvd, h1.1, h1.2.1,
    isConstacyclicCode_cyclicCodeOfGenPoly ex6g₂_dvd, h2.1, h2.2.1⟩

/-- Ternary `[12, 8, 3]` optimal code `Ψ(C_1 e_1 + C_2 e_2) = C_1 + C_2` and its explicit
generator matrix `ex6GenMatrix`. -/
theorem ex6_image_optimal_and_generatorMatrix :
    let C₁ : LinearCode (ZMod 3) (Fin 12) := cyclicCodeOfGenPoly 12 ex6g₁
    let C₂ : LinearCode (ZMod 3) (Fin 12) := cyclicCodeOfGenPoly 12 ex6g₂
    let C := psiCode (ZMod 3) (assembleCode ![C₁, C₂])
    Module.finrank (ZMod 3) C = 8 ∧
      (C : Set (Fin 12 → ZMod 3)).hammingMinDist = 3 ∧
      IsOptimalLinearCode (ZMod 3) 12 8 3 ∧
      C.IsGeneratorMatrix ex6GenMatrix := by
  intro C₁ C₂ C
  obtain ⟨hdim, hne, hgen, hgen_eq, hH⟩ :=
    psiCode_sysGen_data (k := 8) (r := 4) (r₁ := 8) (r₂ := 8)
      (by decide) (by decide) (by decide) (by decide)
      ex6g₁Vec ex6g₂Vec ex6g₁_dvd ex6g₂_dvd ex6g₁_natDegree ex6g₂_natDegree
      (by decide) (by decide) ex6ParityBlock ex6Q₁ ex6Q₂ (by decide)
  have hd_ge : 3 ≤ (C : Set (Fin 12 → ZMod 3)).hammingMinDist :=
    three_le_hammingMinDist_of_cols hne hH (by decide) (by decide)
  have hd_le : (C : Set (Fin 12 → ZMod 3)).hammingMinDist ≤ 3 :=
    (Set.hammingMinDist_le_hammingNorm C.zero_mem
      (hgen_eq.le (Matrix.row_mem_generatedBy ex6GenMatrix 3))
      (by decide : (ex6GenMatrix.row 3 : Fin 12 → ZMod 3) ≠ 0)).trans_eq
      (by decide : hammingNorm (ex6GenMatrix.row 3) = 3)
  have hd : (C : Set (Fin 12 → ZMod 3)).hammingMinDist = 3 := le_antisymm hd_le hd_ge
  have hopt : IsOptimalLinearCode (ZMod 3) 12 8 3 :=
    ⟨⟨C, hdim, hd⟩, fun D hDk ↦ not_exists_linearCode_zmod_three_12_8_4 D hDk⟩
  exact ⟨hdim, hd, hopt, hgen⟩

end Example6

end Papers.arxiv_2205_08964
