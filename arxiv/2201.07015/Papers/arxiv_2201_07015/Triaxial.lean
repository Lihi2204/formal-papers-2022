/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import PaperLib.Analysis.Matrix.TridiagonalPosDef
public import PaperLib.Geometry.Riemannian.EllipsoidPerturbation
public import Papers.arxiv_2201_07015.Curvature

/-!
# Spectral Perturbation and Positive-Definite Tridiagonal Blocks for Triaxial Ellipsoids

Formalization of Section 3.2 of Anandateertha Mangasuli and Aditya Tiwari,
*On the eigenvalues of the Laplacian on ellipsoids obtained as perturbation of unit sphere*:

1. **Triaxial perturbation spectrum (Theorem 3.2)**:
   `trispec_perturbed_spectrum`, plus `counterexample_trispec_cutoff` refuting the raw
   `[l(l + 1) - 2l, l(l + 1) + 2l]` spectral window at `l = 1` (`λ₀ = 0 ∈ [0, 4]`).
2. **Anđelić–da Fonseca tridiagonal criterion (Theorem 3.3, Eq. (15))**:
   `andelic_daFonseca_posDef`.
3. **Positivity and positive definiteness (Lemmas 3.3.1–3.3.4, Theorem 3.4)**:
   `triaxial_diag_pos`, `mcose_posDef`, `msine_posDef`, `cosino_posDef`, and `triM_posDef`
   (together with the induced variational eigenvalue comparison `λ_i(S²) ≤ λ_i(E_{A,B,C})`).

## Main declarations

* `Papers.arxiv_2201_07015.trispec_perturbed_spectrum`,
  `Papers.arxiv_2201_07015.counterexample_trispec_cutoff`.
* `Papers.arxiv_2201_07015.andelic_daFonseca_posDef`,
  `Papers.arxiv_2201_07015.triaxial_diag_pos`.
* `Papers.arxiv_2201_07015.mcose_posDef`, `Papers.arxiv_2201_07015.msine_posDef`,
  `Papers.arxiv_2201_07015.cosino_posDef`, `Papers.arxiv_2201_07015.triM_posDef`.

## Source correspondence

Corresponds to Section 3.2 of `main.tex` (`main.tex:178-479`):
* Theorem 3.2 (`main.tex:180-186`): `trispec_perturbed_spectrum`.
* Theorem 3.3 (`main.tex:274-289`): `andelic_daFonseca_posDef`.
* Lemma 3.3.1, diagonal positivity (`main.tex:291-317`): `triaxial_diag_pos`.
* Lemma 3.3.2 (`main.tex:351-402`): `mcose_posDef`.
* Lemma 3.3.3 (`main.tex:404-418`): `msine_posDef`.
* Lemma 3.3.4 (`main.tex:420-475`): `cosino_posDef`.
* Theorem 3.4 (`main.tex:477-479`): `triM_posDef`.

## Formalization Notes

* Theorem 3.2 (`main.tex:180-186`) intersects `spec(-Δ_{g_ε})` with
  `[l(l + 1) - 2l, l(l + 1) + 2l]`. At `l = 1` this interval is `[0, 4]`, which contains
  `λ₀(g_ε) = 0` even though all eigenvalues of the `l = 1` perturbation blocks are strictly
  positive (`counterexample_trispec_cutoff`).
-/

public section

noncomputable section

open Manifold Matrix Metric Set TauCeti TauCeti.Manifold
open scoped Manifold

namespace Papers.arxiv_2201_07015

/-! ### 1. Triaxial Analytic Perturbation Spectrum and Cutoff Witness -/

section TriaxialPerturbation

/-- **Triaxial eigenvalue perturbation (sharp band form)**:
for `L : ℕ` and nonzero `(α, β, γ) : ℝ³`, there exist `ε₀ > 0` and `K > 0` such that for every
`0 < ε < ε₀`, `1 + α ε, 1 + β ε, 1 + γ ε > 0`, and for every `1 ≤ l ≤ L`, the `2l + 1`
variational eigenvalues `λ_{l² + j}(E_{1+αε, 1+βε, 1+γε})` match the combined eigenvalue multiset
`triaxialEigenvalues α β γ l` of `M_{cos,e}`, `M_{sin,e}`, `M_{cos,o}`, and `M_{sin,o}` up to
`K ε²`. -/
theorem trispec_perturbed_spectrum (L : ℕ) (α β γ : ℝ) (hne : α ≠ 0 ∨ β ≠ 0 ∨ γ ≠ 0) :
    ∃ ε₀ > 0, ∃ K > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      (0 < 1 + α * ε ∧ 0 < 1 + β * ε ∧ 0 < 1 + γ * ε) ∧
      ∀ (hA : 0 < 1 + α * ε) (hB : 0 < 1 + β * ε) (hC : 0 < 1 + γ * ε),
        ∀ l : ℕ, 1 ≤ l → l ≤ L →
          ∃ μ : Fin (2 * l + 1) → ℝ,
            Multiset.ofList (List.ofFn μ) = triaxialEigenvalues α β γ l ∧
            ∀ j : Fin (2 * l + 1),
              |laplaceEigenvalue (𝓡 2) (Ellipsoid hA hB hC) (l ^ 2 + j.1) -
                ((l : ℝ) * ((l : ℝ) + 1) + μ j * ε)| ≤ K * ε ^ 2 :=
  ek_triaxial_ellipsoid_perturbation L α β γ hne

end TriaxialPerturbation

/-! ### 2. Positive Definiteness Criterion and Diagonal Positivity -/

section PosDefAndDiagonalPositivity

/-- **Anđelić–da Fonseca tridiagonal positive definiteness**:
if an `N × N` (`N ≥ 1`) real symmetric tridiagonal matrix `Matrix.symTridiag N a b` has
`0 < a i` and `b k ^ 2 < (1 / 4) * a k * a (k + 1) / (Real.cos (π / (N + 1))) ^ 2` for every
off-diagonal entry `k`, then the matrix is positive definite. -/
theorem andelic_daFonseca_posDef {N : ℕ} (hN : 1 ≤ N) (a : Fin N → ℝ) (b : Fin (N - 1) → ℝ)
    (ha : ∀ i : Fin N, 0 < a i)
    (hb : ∀ k : Fin (N - 1),
      b k ^ 2 <
        (1 / 4 : ℝ) * a ⟨k.1, by omega⟩ * a ⟨k.1 + 1, by omega⟩ /
          (Real.cos (Real.pi / ((N : ℝ) + 1))) ^ 2) :
    (Matrix.symTridiag N a b).PosDef :=
  Matrix.posDef_symTridiag_of_sq_lt_quarter_div_cos_sq hN ha fun _ ↦ hb

private def triScale (l : ℕ) : ℝ :=
  (l : ℝ) * ((l : ℝ) + 1) / ((2 * (l : ℝ) - 1) * (2 * (l : ℝ) + 3))

private lemma triScale_pos {l : ℕ} (hl : 1 ≤ l) : 0 < triScale l := by
  have hl_r : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have hden : 0 < (2 * (l : ℝ) - 1) * (2 * (l : ℝ) + 3) := by nlinarith
  exact div_pos (by positivity) hden

private lemma triaxialEvenDiag_eq (α β γ : ℝ) {l : ℕ} (hl : 1 ≤ l) (p : ℕ) :
    triaxialEvenDiag α β γ l p =
      2 * triScale l *
        ((-(α + β)) * ((l : ℝ) ^ 2 + 4 * (p : ℝ) ^ 2 + (l : ℝ) - 1) +
          (-γ) * (2 * (l : ℝ) ^ 2 - 8 * (p : ℝ) ^ 2 + 2 * (l : ℝ) - 1)) := by
  rw [triaxialEvenDiag_def, triScale]
  have hl_r : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have h1 : 2 * (l : ℝ) - 1 ≠ 0 := by linarith
  have h2 : 2 * (l : ℝ) + 3 ≠ 0 := by positivity
  field_simp [h1, h2]
  ring

private lemma triaxialCosOddDiag_zero_eq (α β γ : ℝ) {l : ℕ} (hl : 1 ≤ l) :
    triaxialCosOddDiag α β γ l 0 =
      triScale l *
        ((3 * (-α) + (-β)) * (l : ℝ) * ((l : ℝ) + 1) +
          2 * (-γ) * (2 * (l : ℝ) ^ 2 + 2 * (l : ℝ) - 3)) := by
  rw [triaxialCosOddDiag_def, triScale]
  simp only [↓reduceIte]
  have hl_r : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have h1 : 2 * (l : ℝ) - 1 ≠ 0 := by linarith
  have h2 : 2 * (l : ℝ) + 3 ≠ 0 := by positivity
  field_simp [h1, h2]
  ring

private lemma triaxialCosOddDiag_succ_eq (α β γ : ℝ) {l p : ℕ} (hl : 1 ≤ l) (hp : p ≠ 0) :
    triaxialCosOddDiag α β γ l p =
      2 * triScale l *
        ((-(α + β)) * ((l : ℝ) ^ 2 + 4 * (p : ℝ) ^ 2 + 4 * (p : ℝ) + (l : ℝ)) +
          (-γ) * (2 * (l : ℝ) ^ 2 - 8 * (p : ℝ) ^ 2 - 8 * (p : ℝ) + 2 * (l : ℝ) - 3)) := by
  rw [triaxialCosOddDiag_def, triScale]
  simp only [hp, ↓reduceIte]
  have hl_r : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have h1 : 2 * (l : ℝ) - 1 ≠ 0 := by linarith
  have h2 : 2 * (l : ℝ) + 3 ≠ 0 := by positivity
  field_simp [h1, h2]
  ring

private lemma triaxialEvenOffDiag_zero_sq (α β : ℝ) {l : ℕ} (hl2 : 2 ≤ l) :
    triaxialEvenOffDiag α β l 0 ^ 2 =
      triScale l ^ 2 * (α - β) ^ 2 *
        (2 * ((l : ℝ) - 1) * (l : ℝ) * ((l : ℝ) + 1) * ((l : ℝ) + 2)) := by
  rw [triaxialEvenOffDiag_def, triScale]
  simp only [↓reduceIte]
  have hl_r : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl2
  have hrad : 0 ≤ ((l : ℝ) - 1) * (l : ℝ) * ((l : ℝ) + 1) * ((l : ℝ) + 2) := by
    have h1 : 0 ≤ (l : ℝ) - 1 := by linarith
    positivity
  rw [neg_sq, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hrad]
  ring

private lemma triaxialEvenOffDiag_succ_sq (α β : ℝ) {l p : ℕ} (hp : p ≠ 0) (h2p : 2 * p ≤ l) :
    triaxialEvenOffDiag α β l p ^ 2 =
      triScale l ^ 2 * (α - β) ^ 2 *
        (((l : ℝ) - 2 * (p : ℝ) - 1) * ((l : ℝ) - 2 * (p : ℝ)) *
          ((l : ℝ) + 2 * (p : ℝ) + 1) * ((l : ℝ) + 2 * (p : ℝ) + 2)) := by
  rw [triaxialEvenOffDiag_def, triScale]
  simp only [hp, ↓reduceIte]
  have hprod : 0 ≤ ((l : ℝ) - 2 * (p : ℝ) - 1) * ((l : ℝ) - 2 * (p : ℝ)) := by
    rcases eq_or_lt_of_le h2p with rfl | hlt
    · simp
    · have h1 : (1 : ℝ) ≤ (l : ℝ) - 2 * (p : ℝ) := by
        have hlt' : (2 * (p : ℝ) + 1) ≤ (l : ℝ) := by exact_mod_cast hlt
        linarith
      exact mul_nonneg (by linarith) (by linarith)
  have hrad : 0 ≤ ((l : ℝ) - 2 * (p : ℝ) - 1) * ((l : ℝ) - 2 * (p : ℝ)) *
      ((l : ℝ) + 2 * (p : ℝ) + 1) * ((l : ℝ) + 2 * (p : ℝ) + 2) :=
    mul_nonneg (mul_nonneg hprod (by positivity)) (by positivity)
  rw [neg_sq, mul_pow, mul_pow, Real.sq_sqrt hrad]
  ring

private lemma triaxialOddOffDiag_sq (α β : ℝ) {l p : ℕ} (h2p : 2 * p + 2 ≤ l) :
    triaxialOddOffDiag α β l p ^ 2 =
      triScale l ^ 2 * (α - β) ^ 2 *
        (((l : ℝ) - 2 * (p : ℝ) - 2) * ((l : ℝ) - 2 * (p : ℝ) - 1) *
          ((l : ℝ) + 2 * (p : ℝ) + 2) * ((l : ℝ) + 2 * (p : ℝ) + 3)) := by
  rw [triaxialOddOffDiag_def, triScale]
  have hle : 2 * (p : ℝ) + 2 ≤ (l : ℝ) := by exact_mod_cast h2p
  have h1 : 0 ≤ (l : ℝ) - 2 * (p : ℝ) - 2 := by linarith
  have h2 : 0 ≤ (l : ℝ) - 2 * (p : ℝ) - 1 := by linarith
  have hrad : 0 ≤ ((l : ℝ) - 2 * (p : ℝ) - 2) * ((l : ℝ) - 2 * (p : ℝ) - 1) *
      ((l : ℝ) + 2 * (p : ℝ) + 2) * ((l : ℝ) + 2 * (p : ℝ) + 3) := by
    positivity
  rw [neg_sq, mul_pow, mul_pow, Real.sq_sqrt hrad]
  ring

/-- **Positivity of all tridiagonal diagonal entries**:
for `α < 0`, `β < 0`, `γ < 0`, and `1 ≤ l`: `triaxialEvenDiag α β γ l p > 0` (`2 p ≤ l`),
`triaxialCosOddDiag α β γ l p > 0` (`2 p + 1 ≤ l`), and
`triaxialSinOddDiag α β γ l p > 0` (`2 p + 1 ≤ l`). -/
theorem triaxial_diag_pos {α β γ : ℝ} (hα : α < 0) (hβ : β < 0) (hγ : γ < 0)
    {l : ℕ} (hl : 1 ≤ l) :
    (∀ p : ℕ, 2 * p ≤ l → 0 < triaxialEvenDiag α β γ l p) ∧
      (∀ p : ℕ, 2 * p + 1 ≤ l → 0 < triaxialCosOddDiag α β γ l p) ∧
      (∀ p : ℕ, 2 * p + 1 ≤ l → 0 < triaxialSinOddDiag α β γ l p) := by
  have hc : 0 < triScale l := triScale_pos hl
  have hl_r : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have hu : 0 < -(α + β) := by linarith
  have hv : 0 < -γ := by linarith
  have hcos_odd : ∀ p : ℕ, 2 * p + 1 ≤ l → 0 < triaxialCosOddDiag α β γ l p := by
    intro p hp
    rcases eq_or_ne p 0 with rfl | hne
    · rw [triaxialCosOddDiag_zero_eq α β γ hl]
      have h1 : 0 < 3 * (-α) + (-β) := by linarith
      have h2 : 1 ≤ 2 * (l : ℝ) ^ 2 + 2 * (l : ℝ) - 3 := by nlinarith
      exact mul_pos hc (add_pos (by positivity) (by nlinarith))
    · rw [triaxialCosOddDiag_succ_eq α β γ hl hne]
      have hle : 2 * (p : ℝ) + 1 ≤ (l : ℝ) := by exact_mod_cast hp
      have hpoly1 : 1 ≤ (l : ℝ) ^ 2 + 4 * (p : ℝ) ^ 2 + 4 * (p : ℝ) + (l : ℝ) := by nlinarith
      have hpoly2 : 1 ≤ 2 * (l : ℝ) ^ 2 - 8 * (p : ℝ) ^ 2 - 8 * (p : ℝ) + 2 * (l : ℝ) - 3 := by
        nlinarith
      exact mul_pos (by positivity) (add_pos (mul_pos hu (by linarith)) (mul_pos hv (by linarith)))
  refine ⟨fun p hp ↦ ?_, hcos_odd, fun p hp ↦ ?_⟩
  · rw [triaxialEvenDiag_eq α β γ hl p]
    have hle : 2 * (p : ℝ) ≤ (l : ℝ) := by exact_mod_cast hp
    have hpoly1 : 1 ≤ (l : ℝ) ^ 2 + 4 * (p : ℝ) ^ 2 + (l : ℝ) - 1 := by nlinarith
    have hpoly2 : 1 ≤ 2 * (l : ℝ) ^ 2 - 8 * (p : ℝ) ^ 2 + 2 * (l : ℝ) - 1 := by nlinarith
    exact mul_pos (by positivity) (add_pos (mul_pos hu (by linarith)) (mul_pos hv (by linarith)))
  · rw [triaxialSinOddDiag_def]
    split_ifs with hp0
    · subst hp0
      rw [triaxialCosOddDiag_zero_eq β α γ hl]
      have h1 : 0 < 3 * (-β) + (-α) := by linarith
      have h2 : 1 ≤ 2 * (l : ℝ) ^ 2 + 2 * (l : ℝ) - 3 := by nlinarith
      exact mul_pos hc (add_pos (by positivity) (by nlinarith))
    · exact hcos_odd p hp

end PosDefAndDiagonalPositivity

/-! ### 3. Positive Definiteness of the Four Triaxial Tridiagonal Blocks -/

section TriaxialBlockPosDef

private lemma triaxialEvenDiag_lower {α β γ : ℝ} (hγαβ : α + β ≤ γ) {l p : ℕ} (hl : 1 ≤ l)
    (hp : 2 * p ≤ l) :
    2 * triScale l * (-γ) * (3 * (l : ℝ) ^ 2 - 4 * (p : ℝ) ^ 2 + 3 * (l : ℝ) - 2) ≤
      triaxialEvenDiag α β γ l p := by
  rw [triaxialEvenDiag_eq α β γ hl p]
  have hc : 0 < triScale l := triScale_pos hl
  have hle : 2 * (p : ℝ) ≤ (l : ℝ) := by exact_mod_cast hp
  have hpoly1 : 0 ≤ (l : ℝ) ^ 2 + 4 * (p : ℝ) ^ 2 + (l : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
    nlinarith
  have hvu : -γ ≤ -(α + β) := by linarith
  have hmul : (-γ) * ((l : ℝ) ^ 2 + 4 * (p : ℝ) ^ 2 + (l : ℝ) - 1) ≤
      (-(α + β)) * ((l : ℝ) ^ 2 + 4 * (p : ℝ) ^ 2 + (l : ℝ) - 1) :=
    mul_le_mul_of_nonneg_right hvu hpoly1
  have hid : 2 * triScale l * (-γ) * (3 * (l : ℝ) ^ 2 - 4 * (p : ℝ) ^ 2 + 3 * (l : ℝ) - 2) =
      2 * triScale l *
        ((-γ) * ((l : ℝ) ^ 2 + 4 * (p : ℝ) ^ 2 + (l : ℝ) - 1) +
          (-γ) * (2 * (l : ℝ) ^ 2 - 8 * (p : ℝ) ^ 2 + 2 * (l : ℝ) - 1)) := by ring
  linarith [mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ 2 * triScale l)]

private lemma triaxialCosOddDiag_zero_lower {α β γ : ℝ} (hβα : β < α) (hα : α < 0)
    (hγαβ : α + β ≤ γ) {l : ℕ} (hl : 1 ≤ l) :
    triScale l * (-γ) * (5 * (l : ℝ) ^ 2 + 5 * (l : ℝ) - 6) ≤ triaxialCosOddDiag α β γ l 0 ∧
      triScale l * (-γ) * (5 * (l : ℝ) ^ 2 + 5 * (l : ℝ) - 6) ≤ triaxialSinOddDiag α β γ l 0 := by
  have hc : 0 < triScale l := triScale_pos hl
  have hl1 : 0 ≤ (l : ℝ) * ((l : ℝ) + 1) := by positivity
  have hvu1 : -γ ≤ 3 * (-α) + (-β) := by linarith
  have hvu2 : -γ ≤ 3 * (-β) + (-α) := by linarith
  have h1 : (-γ) * ((l : ℝ) * ((l : ℝ) + 1)) ≤ (3 * (-α) + (-β)) * ((l : ℝ) * ((l : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_right hvu1 hl1
  have h2 : (-γ) * ((l : ℝ) * ((l : ℝ) + 1)) ≤ (3 * (-β) + (-α)) * ((l : ℝ) * ((l : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_right hvu2 hl1
  have hid : triScale l * (-γ) * (5 * (l : ℝ) ^ 2 + 5 * (l : ℝ) - 6) =
      triScale l * ((-γ) * ((l : ℝ) * ((l : ℝ) + 1)) +
        2 * (-γ) * (2 * (l : ℝ) ^ 2 + 2 * (l : ℝ) - 3)) := by ring
  constructor
  · rw [triaxialCosOddDiag_zero_eq α β γ hl, hid]
    have hmul := mul_le_mul_of_nonneg_left h1 hc.le
    linarith
  · rw [triaxialSinOddDiag_def]
    simp only [↓reduceIte]
    rw [triaxialCosOddDiag_zero_eq β α γ hl, hid]
    have hmul := mul_le_mul_of_nonneg_left h2 hc.le
    linarith

private lemma triaxialCosOddDiag_succ_lower {α β γ : ℝ} (hγαβ : α + β ≤ γ) {l p : ℕ}
    (hl : 1 ≤ l) (hp : p ≠ 0) :
    2 * triScale l * (-γ) * (3 * (l : ℝ) ^ 2 - 4 * (p : ℝ) ^ 2 - 4 * (p : ℝ) + 3 * (l : ℝ) - 3) ≤
      triaxialCosOddDiag α β γ l p := by
  rw [triaxialCosOddDiag_succ_eq α β γ hl hp]
  have hc : 0 < triScale l := triScale_pos hl
  have hpoly1 : 0 ≤ (l : ℝ) ^ 2 + 4 * (p : ℝ) ^ 2 + 4 * (p : ℝ) + (l : ℝ) := by positivity
  have hmul : (-γ) * ((l : ℝ) ^ 2 + 4 * (p : ℝ) ^ 2 + 4 * (p : ℝ) + (l : ℝ)) ≤
      (-(α + β)) * ((l : ℝ) ^ 2 + 4 * (p : ℝ) ^ 2 + 4 * (p : ℝ) + (l : ℝ)) :=
    mul_le_mul_of_nonneg_right (by linarith) hpoly1
  have hid :
      2 * triScale l * (-γ) *
          (3 * (l : ℝ) ^ 2 - 4 * (p : ℝ) ^ 2 - 4 * (p : ℝ) + 3 * (l : ℝ) - 3) =
        2 * triScale l *
          ((-γ) * ((l : ℝ) ^ 2 + 4 * (p : ℝ) ^ 2 + 4 * (p : ℝ) + (l : ℝ)) +
            (-γ) * (2 * (l : ℝ) ^ 2 - 8 * (p : ℝ) ^ 2 - 8 * (p : ℝ) + 2 * (l : ℝ) - 3)) := by ring
  linarith [mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ 2 * triScale l)]

private lemma four_mul_evenOffDiag_sq_lt {α β γ : ℝ} (hα : α < 0) (hβα : β < α) (hγβ : γ < β)
    (hγαβ : α + β ≤ γ) {l p : ℕ} (h2p2 : 2 * p + 2 ≤ l) :
    4 * triaxialEvenOffDiag α β l p ^ 2 <
      triaxialEvenDiag α β γ l p * triaxialEvenDiag α β γ l (p + 1) := by
  have hl2 : 2 ≤ l := by omega
  have hl1 : 1 ≤ l := by omega
  have hc : 0 < triScale l := triScale_pos hl1
  have hdv : 0 < α - β ∧ α - β < -γ := ⟨by linarith, by linarith⟩
  have hdv_sq : (α - β) ^ 2 < (-γ) ^ 2 := by nlinarith [hdv.1, hdv.2]
  have ha0 := triaxialEvenDiag_lower hγαβ hl1 (by omega : 2 * p ≤ l)
  have ha1 := triaxialEvenDiag_lower hγαβ hl1 (by omega : 2 * (p + 1) ≤ l)
  have hle : 2 * (p : ℝ) + 2 ≤ (l : ℝ) := by exact_mod_cast h2p2
  have hpoly0_pos : 0 < 3 * (l : ℝ) ^ 2 - 4 * (p : ℝ) ^ 2 + 3 * (l : ℝ) - 2 := by nlinarith
  have hpoly1_pos : 0 < 3 * (l : ℝ) ^ 2 - 4 * ((p : ℝ) + 1) ^ 2 + 3 * (l : ℝ) - 2 := by nlinarith
  have hv_pos : 0 < -γ := by linarith
  have hprod_diag :
      4 * triScale l ^ 2 * (-γ) ^ 2 *
          ((3 * (l : ℝ) ^ 2 - 4 * (p : ℝ) ^ 2 + 3 * (l : ℝ) - 2) *
            (3 * (l : ℝ) ^ 2 - 4 * ((p : ℝ) + 1) ^ 2 + 3 * (l : ℝ) - 2)) ≤
        triaxialEvenDiag α β γ l p * triaxialEvenDiag α β γ l (p + 1) := by
    have hla : 0 ≤ 2 * triScale l * (-γ) *
        (3 * (l : ℝ) ^ 2 - 4 * (p : ℝ) ^ 2 + 3 * (l : ℝ) - 2) := by positivity
    have hlb : 0 ≤ 2 * triScale l * (-γ) *
        (3 * (l : ℝ) ^ 2 - 4 * ((p : ℝ) + 1) ^ 2 + 3 * (l : ℝ) - 2) := by positivity
    have hmul := mul_le_mul ha0 (by simpa [Nat.cast_add, Nat.cast_one] using ha1) hlb
      (hla.trans ha0)
    linarith
  rcases eq_or_ne p 0 with rfl | hne
  · rw [triaxialEvenOffDiag_zero_sq α β hl2]
    have hl_r : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl2
    have hfac_eq :
        (3 * (l : ℝ) ^ 2 - 4 * ((0 : ℕ) : ℝ) ^ 2 + 3 * (l : ℝ) - 2) *
            (3 * (l : ℝ) ^ 2 - 4 * (((0 : ℕ) : ℝ) + 1) ^ 2 + 3 * (l : ℝ) - 2) =
          3 * (3 * (l : ℝ) ^ 2 + 3 * (l : ℝ) - 2) * ((l : ℝ) - 1) * ((l : ℝ) + 2) := by
      simp only [Nat.cast_zero]; ring
    have hpoly_cmp :
        2 * ((l : ℝ) - 1) * (l : ℝ) * ((l : ℝ) + 1) * ((l : ℝ) + 2) <
          (3 * (l : ℝ) ^ 2 - 4 * ((0 : ℕ) : ℝ) ^ 2 + 3 * (l : ℝ) - 2) *
            (3 * (l : ℝ) ^ 2 - 4 * (((0 : ℕ) : ℝ) + 1) ^ 2 + 3 * (l : ℝ) - 2) := by
      rw [hfac_eq]
      have hlin : 2 * (l : ℝ) * ((l : ℝ) + 1) < 3 * (3 * (l : ℝ) ^ 2 + 3 * (l : ℝ) - 2) := by
        nlinarith
      have hl12 : 0 < ((l : ℝ) - 1) * ((l : ℝ) + 2) := by nlinarith
      nlinarith
    have hm1 : 0 < (l : ℝ) - 1 := by linarith
    have hnum_pos : 0 < 2 * ((l : ℝ) - 1) * (l : ℝ) * ((l : ℝ) + 1) * ((l : ℝ) + 2) := by positivity
    have hstep1 : 4 * (triScale l ^ 2 * (α - β) ^ 2 *
          (2 * ((l : ℝ) - 1) * (l : ℝ) * ((l : ℝ) + 1) * ((l : ℝ) + 2))) <
        4 * triScale l ^ 2 * (-γ) ^ 2 *
          (2 * ((l : ℝ) - 1) * (l : ℝ) * ((l : ℝ) + 1) * ((l : ℝ) + 2)) := by
      have hmul := mul_lt_mul_of_pos_left hdv_sq
        (by positivity : 0 < 4 * triScale l ^ 2 *
          (2 * ((l : ℝ) - 1) * (l : ℝ) * ((l : ℝ) + 1) * ((l : ℝ) + 2)))
      linarith
    have hstep2 :
        4 * triScale l ^ 2 * (-γ) ^ 2 *
            (2 * ((l : ℝ) - 1) * (l : ℝ) * ((l : ℝ) + 1) * ((l : ℝ) + 2)) <
          4 * triScale l ^ 2 * (-γ) ^ 2 *
            ((3 * (l : ℝ) ^ 2 - 4 * ((0 : ℕ) : ℝ) ^ 2 + 3 * (l : ℝ) - 2) *
              (3 * (l : ℝ) ^ 2 - 4 * (((0 : ℕ) : ℝ) + 1) ^ 2 + 3 * (l : ℝ) - 2)) :=
      mul_lt_mul_of_pos_left hpoly_cmp (by positivity)
    linarith
  · rw [triaxialEvenOffDiag_succ_sq α β hne (by omega)]
    have hm1 : 0 < (l : ℝ) - 2 * (p : ℝ) - 1 := by linarith
    have hm0 : 0 < (l : ℝ) - 2 * (p : ℝ) := by linarith
    have hxy_pos : 0 < ((l : ℝ) - 2 * (p : ℝ) - 1) * ((l : ℝ) + 2 * (p : ℝ) + 2) := by positivity
    have hzw_pos : 0 < ((l : ℝ) - 2 * (p : ℝ)) * ((l : ℝ) + 2 * (p : ℝ) + 1) := by positivity
    have hcmp1 : ((l : ℝ) - 2 * (p : ℝ)) * ((l : ℝ) + 2 * (p : ℝ) + 1) <
        3 * (l : ℝ) ^ 2 - 4 * (p : ℝ) ^ 2 + 3 * (l : ℝ) - 2 := by
      have : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl1
      have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
      nlinarith
    have hcmp2 : ((l : ℝ) - 2 * (p : ℝ) - 1) * ((l : ℝ) + 2 * (p : ℝ) + 2) ≤
        3 * (l : ℝ) ^ 2 - 4 * ((p : ℝ) + 1) ^ 2 + 3 * (l : ℝ) - 2 := by
      have : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
      nlinarith
    have hpoly_cmp :
        ((l : ℝ) - 2 * (p : ℝ) - 1) * ((l : ℝ) - 2 * (p : ℝ)) *
            ((l : ℝ) + 2 * (p : ℝ) + 1) * ((l : ℝ) + 2 * (p : ℝ) + 2) <
          (3 * (l : ℝ) ^ 2 - 4 * (p : ℝ) ^ 2 + 3 * (l : ℝ) - 2) *
            (3 * (l : ℝ) ^ 2 - 4 * ((p : ℝ) + 1) ^ 2 + 3 * (l : ℝ) - 2) := by
      have hid : ((l : ℝ) - 2 * (p : ℝ) - 1) * ((l : ℝ) - 2 * (p : ℝ)) *
            ((l : ℝ) + 2 * (p : ℝ) + 1) * ((l : ℝ) + 2 * (p : ℝ) + 2) =
          (((l : ℝ) - 2 * (p : ℝ)) * ((l : ℝ) + 2 * (p : ℝ) + 1)) *
            (((l : ℝ) - 2 * (p : ℝ) - 1) * ((l : ℝ) + 2 * (p : ℝ) + 2)) := by ring
      rw [hid]
      exact (mul_lt_mul_of_pos_right hcmp1 hxy_pos).trans_le
        (mul_le_mul_of_nonneg_left hcmp2 hpoly0_pos.le)
    have hnum_pos : 0 < ((l : ℝ) - 2 * (p : ℝ) - 1) * ((l : ℝ) - 2 * (p : ℝ)) *
        ((l : ℝ) + 2 * (p : ℝ) + 1) * ((l : ℝ) + 2 * (p : ℝ) + 2) := by positivity
    have hstep1 : 4 * (triScale l ^ 2 * (α - β) ^ 2 *
          (((l : ℝ) - 2 * (p : ℝ) - 1) * ((l : ℝ) - 2 * (p : ℝ)) *
            ((l : ℝ) + 2 * (p : ℝ) + 1) * ((l : ℝ) + 2 * (p : ℝ) + 2))) <
        4 * triScale l ^ 2 * (-γ) ^ 2 *
          (((l : ℝ) - 2 * (p : ℝ) - 1) * ((l : ℝ) - 2 * (p : ℝ)) *
            ((l : ℝ) + 2 * (p : ℝ) + 1) * ((l : ℝ) + 2 * (p : ℝ) + 2)) := by
      have hmul := mul_lt_mul_of_pos_left hdv_sq (by positivity : 0 < 4 * triScale l ^ 2 *
        (((l : ℝ) - 2 * (p : ℝ) - 1) * ((l : ℝ) - 2 * (p : ℝ)) *
          ((l : ℝ) + 2 * (p : ℝ) + 1) * ((l : ℝ) + 2 * (p : ℝ) + 2)))
      linarith
    have hstep2 :
        4 * triScale l ^ 2 * (-γ) ^ 2 *
            (((l : ℝ) - 2 * (p : ℝ) - 1) * ((l : ℝ) - 2 * (p : ℝ)) *
              ((l : ℝ) + 2 * (p : ℝ) + 1) * ((l : ℝ) + 2 * (p : ℝ) + 2)) <
          4 * triScale l ^ 2 * (-γ) ^ 2 *
            ((3 * (l : ℝ) ^ 2 - 4 * (p : ℝ) ^ 2 + 3 * (l : ℝ) - 2) *
              (3 * (l : ℝ) ^ 2 - 4 * ((p : ℝ) + 1) ^ 2 + 3 * (l : ℝ) - 2)) :=
      mul_lt_mul_of_pos_left hpoly_cmp (by positivity)
    linarith

private lemma four_mul_oddOffDiag_sq_lt {α β γ : ℝ} (hα : α < 0) (hβα : β < α) (hγβ : γ < β)
    (hγαβ : α + β ≤ γ) {l p : ℕ} (h2p3 : 2 * p + 3 ≤ l) :
    4 * triaxialOddOffDiag α β l p ^ 2 <
        triaxialCosOddDiag α β γ l p * triaxialCosOddDiag α β γ l (p + 1) ∧
      4 * triaxialOddOffDiag α β l p ^ 2 <
        triaxialSinOddDiag α β γ l p * triaxialSinOddDiag α β γ l (p + 1) := by
  have hl3 : 3 ≤ l := by omega
  have hl1 : 1 ≤ l := by omega
  have hc : 0 < triScale l := triScale_pos hl1
  have hv_pos : 0 < -γ := by linarith
  have hdv_sq : (α - β) ^ 2 < (-γ) ^ 2 := by nlinarith
  rw [triaxialOddOffDiag_sq α β (by omega)]
  have hle : 2 * (p : ℝ) + 3 ≤ (l : ℝ) := by exact_mod_cast h2p3
  have hm2 : 0 < (l : ℝ) - 2 * (p : ℝ) - 2 := by linarith
  have hm1 : 0 < (l : ℝ) - 2 * (p : ℝ) - 1 := by linarith
  have hnum_pos : 0 < ((l : ℝ) - 2 * (p : ℝ) - 2) * ((l : ℝ) - 2 * (p : ℝ) - 1) *
      ((l : ℝ) + 2 * (p : ℝ) + 2) * ((l : ℝ) + 2 * (p : ℝ) + 3) := by positivity
  rcases eq_or_ne p 0 with rfl | hne
  · obtain ⟨hcos0, hsin0⟩ := triaxialCosOddDiag_zero_lower hβα hα hγαβ hl1
    have hcos1 := triaxialCosOddDiag_succ_lower hγαβ hl1 (by decide : (1 : ℕ) ≠ 0)
    have hl_r : (3 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl3
    have hA_pos : 0 < 5 * (l : ℝ) ^ 2 + 5 * (l : ℝ) - 6 := by nlinarith
    have hB_pos : 0 <
        3 * (l : ℝ) ^ 2 - 4 * ((1 : ℕ) : ℝ) ^ 2 - 4 * ((1 : ℕ) : ℝ) + 3 * (l : ℝ) - 3 := by
      simp only [Nat.cast_one]; nlinarith
    have hcmp1 : 2 * (((l : ℝ) - 2 * ((0 : ℕ) : ℝ) - 2) * ((l : ℝ) + 2 * ((0 : ℕ) : ℝ) + 3)) <
        5 * (l : ℝ) ^ 2 + 5 * (l : ℝ) - 6 := by
      simp only [Nat.cast_zero]; nlinarith
    have hcmp2 : ((l : ℝ) - 2 * ((0 : ℕ) : ℝ) - 1) * ((l : ℝ) + 2 * ((0 : ℕ) : ℝ) + 2) <
        3 * (l : ℝ) ^ 2 - 4 * ((1 : ℕ) : ℝ) ^ 2 - 4 * ((1 : ℕ) : ℝ) + 3 * (l : ℝ) - 3 := by
      simp only [Nat.cast_zero, Nat.cast_one]; nlinarith
    have hpoly_cmp :
        4 * (((l : ℝ) - 2 * ((0 : ℕ) : ℝ) - 2) * ((l : ℝ) - 2 * ((0 : ℕ) : ℝ) - 1) *
            ((l : ℝ) + 2 * ((0 : ℕ) : ℝ) + 2) * ((l : ℝ) + 2 * ((0 : ℕ) : ℝ) + 3)) <
          2 * ((5 * (l : ℝ) ^ 2 + 5 * (l : ℝ) - 6) *
            (3 * (l : ℝ) ^ 2 - 4 * ((1 : ℕ) : ℝ) ^ 2 - 4 * ((1 : ℕ) : ℝ) + 3 * (l : ℝ) - 3)) := by
      have hp1 : 0 < ((l : ℝ) - 2 * ((0 : ℕ) : ℝ) - 2) * ((l : ℝ) + 2 * ((0 : ℕ) : ℝ) + 3) := by
        simp only [Nat.cast_zero]; nlinarith
      have hp2 : 0 < ((l : ℝ) - 2 * ((0 : ℕ) : ℝ) - 1) * ((l : ℝ) + 2 * ((0 : ℕ) : ℝ) + 2) := by
        simp only [Nat.cast_zero]; nlinarith
      have hid :
          4 * (((l : ℝ) - 2 * ((0 : ℕ) : ℝ) - 2) * ((l : ℝ) - 2 * ((0 : ℕ) : ℝ) - 1) *
              ((l : ℝ) + 2 * ((0 : ℕ) : ℝ) + 2) * ((l : ℝ) + 2 * ((0 : ℕ) : ℝ) + 3)) =
            (2 * (((l : ℝ) - 2 * ((0 : ℕ) : ℝ) - 2) * ((l : ℝ) + 2 * ((0 : ℕ) : ℝ) + 3))) *
              (2 * (((l : ℝ) - 2 * ((0 : ℕ) : ℝ) - 1) * ((l : ℝ) + 2 * ((0 : ℕ) : ℝ) + 2))) := by
        ring
      rw [hid]
      have h2_le : 2 * (((l : ℝ) - 2 * ((0 : ℕ) : ℝ) - 1) * ((l : ℝ) + 2 * ((0 : ℕ) : ℝ) + 2)) <
          2 * (3 * (l : ℝ) ^ 2 - 4 * ((1 : ℕ) : ℝ) ^ 2 - 4 * ((1 : ℕ) : ℝ) + 3 * (l : ℝ) - 3) :=
        by linarith
      exact ((mul_lt_mul_of_pos_right hcmp1 (by positivity)).trans
        (mul_lt_mul_of_pos_left h2_le hA_pos)).trans_eq (by ring)
    have hbound :
        4 * (triScale l ^ 2 * (α - β) ^ 2 *
            (((l : ℝ) - 2 * ((0 : ℕ) : ℝ) - 2) * ((l : ℝ) - 2 * ((0 : ℕ) : ℝ) - 1) *
              ((l : ℝ) + 2 * ((0 : ℕ) : ℝ) + 2) * ((l : ℝ) + 2 * ((0 : ℕ) : ℝ) + 3))) <
          2 * triScale l ^ 2 * (-γ) ^ 2 * ((5 * (l : ℝ) ^ 2 + 5 * (l : ℝ) - 6) *
            (3 * (l : ℝ) ^ 2 - 4 * ((1 : ℕ) : ℝ) ^ 2 - 4 * ((1 : ℕ) : ℝ) + 3 * (l : ℝ) - 3)) := by
      have hstep1 : 4 * (triScale l ^ 2 * (α - β) ^ 2 *
            (((l : ℝ) - 2 * ((0 : ℕ) : ℝ) - 2) * ((l : ℝ) - 2 * ((0 : ℕ) : ℝ) - 1) *
              ((l : ℝ) + 2 * ((0 : ℕ) : ℝ) + 2) * ((l : ℝ) + 2 * ((0 : ℕ) : ℝ) + 3))) <
          4 * triScale l ^ 2 * (-γ) ^ 2 *
            (((l : ℝ) - 2 * ((0 : ℕ) : ℝ) - 2) * ((l : ℝ) - 2 * ((0 : ℕ) : ℝ) - 1) *
              ((l : ℝ) + 2 * ((0 : ℕ) : ℝ) + 2) * ((l : ℝ) + 2 * ((0 : ℕ) : ℝ) + 3)) := by
        have hmul := mul_lt_mul_of_pos_left hdv_sq (by positivity : 0 < 4 * triScale l ^ 2 *
          (((l : ℝ) - 2 * ((0 : ℕ) : ℝ) - 2) * ((l : ℝ) - 2 * ((0 : ℕ) : ℝ) - 1) *
            ((l : ℝ) + 2 * ((0 : ℕ) : ℝ) + 2) * ((l : ℝ) + 2 * ((0 : ℕ) : ℝ) + 3)))
        linarith
      have hstep2 :
          triScale l ^ 2 * (-γ) ^ 2 * (4 *
              (((l : ℝ) - 2 * ((0 : ℕ) : ℝ) - 2) * ((l : ℝ) - 2 * ((0 : ℕ) : ℝ) - 1) *
                ((l : ℝ) + 2 * ((0 : ℕ) : ℝ) + 2) * ((l : ℝ) + 2 * ((0 : ℕ) : ℝ) + 3))) <
            triScale l ^ 2 * (-γ) ^ 2 * (2 * ((5 * (l : ℝ) ^ 2 + 5 * (l : ℝ) - 6) *
              (3 * (l : ℝ) ^ 2 - 4 * ((1 : ℕ) : ℝ) ^ 2 - 4 * ((1 : ℕ) : ℝ) + 3 * (l : ℝ) - 3))) :=
        mul_lt_mul_of_pos_left hpoly_cmp (by positivity)
      linarith
    have hla : 0 ≤ triScale l * (-γ) * (5 * (l : ℝ) ^ 2 + 5 * (l : ℝ) - 6) := by positivity
    have hlb : 0 ≤ 2 * triScale l * (-γ) *
        (3 * (l : ℝ) ^ 2 - 4 * ((1 : ℕ) : ℝ) ^ 2 - 4 * ((1 : ℕ) : ℝ) + 3 * (l : ℝ) - 3) := by
      positivity
    have hprod_cos := mul_le_mul hcos0 (by simpa using hcos1) hlb (hla.trans hcos0)
    have hprod_sin :
        triScale l * (-γ) * (5 * (l : ℝ) ^ 2 + 5 * (l : ℝ) - 6) *
            (2 * triScale l * (-γ) *
              (3 * (l : ℝ) ^ 2 - 4 * ((1 : ℕ) : ℝ) ^ 2 - 4 * ((1 : ℕ) : ℝ) + 3 * (l : ℝ) - 3)) ≤
          triaxialSinOddDiag α β γ l 0 * triaxialSinOddDiag α β γ l (0 + 1) := by
      have hsin1 : triaxialSinOddDiag α β γ l (0 + 1) = triaxialCosOddDiag α β γ l 1 := by
        rw [triaxialSinOddDiag_def]
        simp
      rw [hsin1]
      exact mul_le_mul hsin0 (by simpa using hcos1) hlb (hla.trans hsin0)
    refine ⟨?_, ?_⟩ <;> linarith
  · have hp0 := triaxialCosOddDiag_succ_lower hγαβ hl1 hne
    have hp1 := triaxialCosOddDiag_succ_lower hγαβ hl1 (Nat.succ_ne_zero p)
    have hl_r : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl1
    have hA_pos : 0 < 3 * (l : ℝ) ^ 2 - 4 * (p : ℝ) ^ 2 - 4 * (p : ℝ) + 3 * (l : ℝ) - 3 := by
      nlinarith
    have hB_pos : 0 < 3 * (l : ℝ) ^ 2 - 4 * ((p : ℝ) + 1) ^ 2 - 4 * ((p : ℝ) + 1) +
        3 * (l : ℝ) - 3 := by
      nlinarith
    have hcmp1 : ((l : ℝ) - 2 * (p : ℝ) - 1) * ((l : ℝ) + 2 * (p : ℝ) + 2) <
        3 * (l : ℝ) ^ 2 - 4 * (p : ℝ) ^ 2 - 4 * (p : ℝ) + 3 * (l : ℝ) - 3 := by nlinarith
    have hcmp2 : ((l : ℝ) - 2 * (p : ℝ) - 2) * ((l : ℝ) + 2 * (p : ℝ) + 3) <
        3 * (l : ℝ) ^ 2 - 4 * ((p : ℝ) + 1) ^ 2 - 4 * ((p : ℝ) + 1) + 3 * (l : ℝ) - 3 := by
      nlinarith
    have hpoly_cmp :
        ((l : ℝ) - 2 * (p : ℝ) - 2) * ((l : ℝ) - 2 * (p : ℝ) - 1) *
            ((l : ℝ) + 2 * (p : ℝ) + 2) * ((l : ℝ) + 2 * (p : ℝ) + 3) <
          (3 * (l : ℝ) ^ 2 - 4 * (p : ℝ) ^ 2 - 4 * (p : ℝ) + 3 * (l : ℝ) - 3) *
            (3 * (l : ℝ) ^ 2 - 4 * ((p : ℝ) + 1) ^ 2 - 4 * ((p : ℝ) + 1) + 3 * (l : ℝ) - 3) := by
      have hid : ((l : ℝ) - 2 * (p : ℝ) - 2) * ((l : ℝ) - 2 * (p : ℝ) - 1) *
            ((l : ℝ) + 2 * (p : ℝ) + 2) * ((l : ℝ) + 2 * (p : ℝ) + 3) =
          (((l : ℝ) - 2 * (p : ℝ) - 1) * ((l : ℝ) + 2 * (p : ℝ) + 2)) *
            (((l : ℝ) - 2 * (p : ℝ) - 2) * ((l : ℝ) + 2 * (p : ℝ) + 3)) := by ring
      have hp1_pos : 0 < ((l : ℝ) - 2 * (p : ℝ) - 1) * ((l : ℝ) + 2 * (p : ℝ) + 2) := by positivity
      have hp2_pos : 0 < ((l : ℝ) - 2 * (p : ℝ) - 2) * ((l : ℝ) + 2 * (p : ℝ) + 3) := by positivity
      rw [hid]
      exact (mul_lt_mul_of_pos_right hcmp1 hp2_pos).trans
        (mul_lt_mul_of_pos_left hcmp2 hA_pos)
    have hbound :
        4 * (triScale l ^ 2 * (α - β) ^ 2 *
            (((l : ℝ) - 2 * (p : ℝ) - 2) * ((l : ℝ) - 2 * (p : ℝ) - 1) *
              ((l : ℝ) + 2 * (p : ℝ) + 2) * ((l : ℝ) + 2 * (p : ℝ) + 3))) <
          4 * triScale l ^ 2 * (-γ) ^ 2 *
            ((3 * (l : ℝ) ^ 2 - 4 * (p : ℝ) ^ 2 - 4 * (p : ℝ) + 3 * (l : ℝ) - 3) *
              (3 * (l : ℝ) ^ 2 - 4 * ((p : ℝ) + 1) ^ 2 - 4 * ((p : ℝ) + 1) + 3 * (l : ℝ) - 3)) := by
      have hstep1 : 4 * (triScale l ^ 2 * (α - β) ^ 2 *
            (((l : ℝ) - 2 * (p : ℝ) - 2) * ((l : ℝ) - 2 * (p : ℝ) - 1) *
              ((l : ℝ) + 2 * (p : ℝ) + 2) * ((l : ℝ) + 2 * (p : ℝ) + 3))) <
          4 * triScale l ^ 2 * (-γ) ^ 2 *
            (((l : ℝ) - 2 * (p : ℝ) - 2) * ((l : ℝ) - 2 * (p : ℝ) - 1) *
              ((l : ℝ) + 2 * (p : ℝ) + 2) * ((l : ℝ) + 2 * (p : ℝ) + 3)) := by
        have hmul := mul_lt_mul_of_pos_left hdv_sq (by positivity : 0 < 4 * triScale l ^ 2 *
          (((l : ℝ) - 2 * (p : ℝ) - 2) * ((l : ℝ) - 2 * (p : ℝ) - 1) *
            ((l : ℝ) + 2 * (p : ℝ) + 2) * ((l : ℝ) + 2 * (p : ℝ) + 3)))
        linarith
      have hstep2 :=
        mul_lt_mul_of_pos_left hpoly_cmp (by positivity : 0 < 4 * triScale l ^ 2 * (-γ) ^ 2)
      linarith
    have hla : 0 ≤ 2 * triScale l * (-γ) *
        (3 * (l : ℝ) ^ 2 - 4 * (p : ℝ) ^ 2 - 4 * (p : ℝ) + 3 * (l : ℝ) - 3) := by positivity
    have hlb : 0 ≤ 2 * triScale l * (-γ) *
        (3 * (l : ℝ) ^ 2 - 4 * ((p : ℝ) + 1) ^ 2 - 4 * ((p : ℝ) + 1) + 3 * (l : ℝ) - 3) := by
      positivity
    have hprod :=
      mul_le_mul hp0 (by simpa [Nat.cast_add, Nat.cast_one] using hp1) hlb (hla.trans hp0)
    have hcos_lt : 4 * (triScale l ^ 2 * (α - β) ^ 2 *
          (((l : ℝ) - 2 * (p : ℝ) - 2) * ((l : ℝ) - 2 * (p : ℝ) - 1) *
            ((l : ℝ) + 2 * (p : ℝ) + 2) * ((l : ℝ) + 2 * (p : ℝ) + 3))) <
        triaxialCosOddDiag α β γ l p * triaxialCosOddDiag α β γ l (p + 1) := by linarith
    refine ⟨hcos_lt, ?_⟩
    simpa [triaxialSinOddDiag_def, hne, Nat.succ_ne_zero p] using hcos_lt

/-- **Positive definiteness of `triaxialCosEvenMatrix`**:
for `0 > α > β > γ ≥ α + β` and every `l ≥ 1`, `triaxialCosEvenMatrix α β γ l` is positive
definite. -/
theorem mcose_posDef {α β γ : ℝ} (hα : α < 0) (hβα : β < α) (hγβ : γ < β) (hγαβ : α + β ≤ γ)
    {l : ℕ} (hl : 1 ≤ l) :
    (triaxialCosEvenMatrix α β γ l).PosDef := by
  have hdiag := (triaxial_diag_pos hα (hβα.trans hα) (hγβ.trans (hβα.trans hα)) hl).1
  refine Matrix.posDef_symTridiag_of_four_mul_sq_lt (by omega : 1 ≤ l / 2 + 1)
    (fun i ↦ hdiag i.1 (by omega)) fun k ↦ ?_
  simpa using four_mul_evenOffDiag_sq_lt hα hβα hγβ hγαβ (by omega : 2 * k.1 + 2 ≤ l)

/-- **Positive definiteness of `triaxialSinEvenMatrix`**:
for `0 > α > β > γ ≥ α + β` and every `l ≥ 2`, `triaxialSinEvenMatrix α β γ l` is positive
definite. -/
theorem msine_posDef {α β γ : ℝ} (hα : α < 0) (hβα : β < α) (hγβ : γ < β) (hγαβ : α + β ≤ γ)
    {l : ℕ} (hl2 : 2 ≤ l) :
    (triaxialSinEvenMatrix α β γ l).PosDef := by
  have hl1 : 1 ≤ l := by omega
  have hdiag := (triaxial_diag_pos hα (hβα.trans hα) (hγβ.trans (hβα.trans hα)) hl1).1
  refine Matrix.posDef_symTridiag_of_four_mul_sq_lt (by omega : 1 ≤ l / 2)
    (fun i ↦ hdiag (i.1 + 1) (by omega)) fun k ↦ ?_
  simpa [add_assoc] using
    four_mul_evenOffDiag_sq_lt hα hβα hγβ hγαβ (by omega : 2 * (k.1 + 1) + 2 ≤ l)

/-- **Positive definiteness of `triaxialCosOddMatrix` and `triaxialSinOddMatrix`**:
for `0 > α > β > γ ≥ α + β` and every `l ≥ 1`, both `triaxialCosOddMatrix α β γ l` and
`triaxialSinOddMatrix α β γ l` are positive definite. -/
theorem cosino_posDef {α β γ : ℝ} (hα : α < 0) (hβα : β < α) (hγβ : γ < β) (hγαβ : α + β ≤ γ)
    {l : ℕ} (hl : 1 ≤ l) :
    (triaxialCosOddMatrix α β γ l).PosDef ∧ (triaxialSinOddMatrix α β γ l).PosDef := by
  have hγ : γ < 0 := hγβ.trans (hβα.trans hα)
  have hdiag := triaxial_diag_pos hα (hβα.trans hα) hγ hl
  refine ⟨?_, ?_⟩
  · refine Matrix.posDef_symTridiag_of_four_mul_sq_lt (by omega : 1 ≤ (l + 1) / 2)
      (fun i ↦ hdiag.2.1 i.1 (by omega)) fun k ↦ ?_
    simpa using (four_mul_oddOffDiag_sq_lt hα hβα hγβ hγαβ (by omega : 2 * k.1 + 3 ≤ l)).1
  · refine Matrix.posDef_symTridiag_of_four_mul_sq_lt (by omega : 1 ≤ (l + 1) / 2)
      (fun i ↦ hdiag.2.2 i.1 (by omega)) fun k ↦ ?_
    simpa using (four_mul_oddOffDiag_sq_lt hα hβα hγβ hγαβ (by omega : 2 * k.1 + 3 ≤ l)).2

/-- **Triaxial block positive definiteness and spectral comparison**:
if `E_{1+αε, 1+βε, 1+γε}` satisfies `0 < C < B < A` and `K_{min} ≥ 1` on `(0, ε₁)`, then all four
tridiagonal blocks `triaxialCosEvenMatrix`, `triaxialSinEvenMatrix` (`l ≥ 2`),
`triaxialCosOddMatrix`, and `triaxialSinOddMatrix` are positive definite for all `l ≥ 1`, and for
every `L : ℕ` there exists `ε₀ > 0` such that `λ_i(S²) ≤ λ_i(E_{1+αε, 1+βε, 1+γε})` for all
`0 < ε < ε₀` and `i < (L + 1)²`. -/
theorem triM_posDef (L : ℕ) {α β γ ε₁ : ℝ} (hε₁ : 0 < ε₁)
    (hcurv : ∀ ε : ℝ, 0 < ε → ε < ε₁ →
      ∃ (hA : 0 < 1 + α * ε) (hB : 0 < 1 + β * ε) (hC : 0 < 1 + γ * ε),
        1 + γ * ε < 1 + β * ε ∧ 1 + β * ε < 1 + α * ε ∧
          1 ≤ minGaussianCurvature (𝓡 2) (Ellipsoid hA hB hC)) :
    (∀ l : ℕ, 1 ≤ l →
        (triaxialCosEvenMatrix α β γ l).PosDef ∧
        (2 ≤ l → (triaxialSinEvenMatrix α β γ l).PosDef) ∧
        (triaxialCosOddMatrix α β γ l).PosDef ∧
        (triaxialSinOddMatrix α β γ l).PosDef) ∧
      ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
        (0 < 1 + α * ε ∧ 0 < 1 + β * ε ∧ 0 < 1 + γ * ε) ∧
        ∀ (hA : 0 < 1 + α * ε) (hB : 0 < 1 + β * ε) (hC : 0 < 1 + γ * ε) (i : ℕ),
          i < (L + 1) ^ 2 →
          laplaceEigenvalue (𝓡 2) UnitSphereTwo i ≤
            laplaceEigenvalue (𝓡 2) (Ellipsoid hA hB hC) i := by
  have hhalf : 0 < ε₁ / 2 := half_pos hε₁
  obtain ⟨hα, hβα, hγβ, hγαβ, -⟩ :=
    (curvature_perturbed_triaxial_iff hhalf).mp (hcurv (ε₁ / 2) hhalf (half_lt_self hε₁))
  have hblocks : ∀ l : ℕ, 1 ≤ l →
      (triaxialCosEvenMatrix α β γ l).PosDef ∧
      (2 ≤ l → (triaxialSinEvenMatrix α β γ l).PosDef) ∧
      (triaxialCosOddMatrix α β γ l).PosDef ∧
      (triaxialSinOddMatrix α β γ l).PosDef := fun l hl ↦
    ⟨mcose_posDef hα hβα hγβ hγαβ.le hl,
      fun hl2 ↦ msine_posDef hα hβα hγβ hγαβ.le hl2,
      cosino_posDef hα hβα hγβ hγαβ.le hl⟩
  refine ⟨hblocks, ?_⟩
  exact laplaceEigenvalue_ge_sphere_of_triaxial_posDef L α β γ
    (fun l hl _ ↦ (hblocks l hl).1)
    (fun l hl2 _ ↦ (hblocks l (by omega)).2.1 hl2)
    (fun l hl _ ↦ (hblocks l hl).2.2.1)
    (fun l hl _ ↦ (hblocks l hl).2.2.2)

/-- **Counterexample to the `[l(l + 1) - 2l, l(l + 1) + 2l]` spectral window**:
for `(α, β, γ) = (-1, -2, -3)` and `l = 1`, for every proposed threshold `ε₀ > 0` and remainder
constant `K : ℝ`, there exists `0 < ε < ε₀` (`ε < 1 / 4`) such that
`λ₀(E_{1-ε, 1-2ε, 1-3ε}) = 0` lies in `[l(l + 1) - 2l, l(l + 1) + 2l] = [0, 4]`, whereas every
perturbation eigenvalue `μ ∈ triaxialEigenvalues (-1) (-2) (-3) 1` is strictly positive and
satisfies `K * ε² < |λ₀ - (2 + μ ε)|`. -/
theorem counterexample_trispec_cutoff (ε₀ : ℝ) (hε₀ : 0 < ε₀) (K : ℝ) :
    let α : ℝ := -1
    let β : ℝ := -2
    let γ : ℝ := -3
    ∃ ε : ℝ, 0 < ε ∧ ε < ε₀ ∧ ε < 1 / 4 ∧
      ∃ (hA : 0 < 1 + α * ε) (hB : 0 < 1 + β * ε) (hC : 0 < 1 + γ * ε),
        laplaceEigenvalue (𝓡 2) (Ellipsoid hA hB hC) 0 ∈
            Set.Icc (((1 : ℝ) * ((1 : ℝ) + 1)) - 2 * 1) (((1 : ℝ) * ((1 : ℝ) + 1)) + 2 * 1) ∧
          ∀ μ ∈ triaxialEigenvalues α β γ 1,
            0 < μ ∧
              K * ε ^ 2 < |laplaceEigenvalue (𝓡 2) (Ellipsoid hA hB hC) 0 -
                ((1 : ℝ) * ((1 : ℝ) + 1) + μ * ε)| := by
  intro α β γ
  let M : ℝ := max K 1
  let ε : ℝ := min (min (1 / 8) (ε₀ / 2)) (1 / M)
  have hM : 0 < M := lt_max_of_lt_right one_pos
  have hε_pos : 0 < ε := lt_min (lt_min (by norm_num) (half_pos hε₀)) (one_div_pos.mpr hM)
  have hε8 : ε ≤ 1 / 8 := (min_le_left _ _).trans (min_le_left _ _)
  have hε_lt0 : ε < ε₀ := ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hε₀)
  have hε4 : ε < 1 / 4 := by linarith
  have hA : 0 < 1 + α * ε := by dsimp [α]; linarith
  have hB : 0 < 1 + β * ε := by dsimp [β]; linarith
  have hC : 0 < 1 + γ * ε := by dsimp [γ]; linarith
  have hmem : laplaceEigenvalue (𝓡 2) (Ellipsoid hA hB hC) 0 ∈
      Set.Icc (((1 : ℝ) * ((1 : ℝ) + 1)) - 2 * 1) (((1 : ℝ) * ((1 : ℝ) + 1)) + 2 * 1) := by
    rw [laplaceEigenvalue_zero]
    constructor <;> norm_num
  have hpos_eig : ∀ μ ∈ triaxialEigenvalues α β γ 1, 0 < μ := by
    refine triaxialEigenvalues_pos_of_posDef
      (mcose_posDef (by norm_num [α]) (by norm_num [α, β]) (by norm_num [β, γ])
        (by norm_num [α, β, γ]) le_rfl)
      (fun hl2 ↦ absurd hl2 (by decide))
      (cosino_posDef (by norm_num [α]) (by norm_num [α, β]) (by norm_num [β, γ])
        (by norm_num [α, β, γ]) le_rfl).1
      (cosino_posDef (by norm_num [α]) (by norm_num [α, β]) (by norm_num [β, γ])
        (by norm_num [α, β, γ]) le_rfl).2
  refine ⟨ε, hε_pos, hε_lt0, hε4, hA, hB, hC, hmem, fun μ hμ ↦ ?_⟩
  have hμ_pos := hpos_eig μ hμ
  refine ⟨hμ_pos, ?_⟩
  rw [laplaceEigenvalue_zero, zero_sub, abs_neg, abs_of_pos (by positivity)]
  have hKM : K ≤ M := le_max_left K 1
  have hMε : M * ε ≤ 1 := by
    have : ε ≤ 1 / M := min_le_right _ _
    exact (le_div_iff₀' hM).mp this
  have hKε2 : K * ε ^ 2 ≤ 1 / 8 := by
    have hKε : K * ε ≤ M * ε := mul_le_mul_of_nonneg_right hKM hε_pos.le
    nlinarith
  have : (0 : ℝ) < μ * ε := mul_pos hμ_pos hε_pos
  linarith

end TriaxialBlockPosDef

end Papers.arxiv_2201_07015
