/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2201_07015.Biaxial
public import Papers.arxiv_2201_07015.Triaxial

/-!
# Main Eigenvalue Comparison Theorem for Perturbed Ellipsoids

Formalization of Theorem 3.5 of Anandateertha Mangasuli and Aditya Tiwari,
*On the eigenvalues of the Laplacian on ellipsoids obtained as perturbation of unit sphere*:

1. **Main theorem (Theorem 3.5, `main.tex:481-487`)**:
   `main_theorem_ellipsoid_perturbation` and `main_theorem_ellipsoid_perturbation_exists`.
   Given `L : ℕ` and any ellipsoid perturbation family `E_{1 + α ε, 1 + β ε, 1 + γ ε}`
   (without assuming an ordering on `α, β, γ`) whose Gaussian curvature is bounded below by `1` on
   a nonempty interval `(0, ε₁)`, there exists `ε₀ > 0` such that for all `0 ≤ ε < ε₀` and all
   indices `i ≤ j` (`j = (L + 1)² - 1`), the variational Laplace–Beltrami eigenvalues satisfy
   `λ_i(S²) ≤ λ_i(E_{1 + α ε, 1 + β ε, 1 + γ ε})`.
2. **Intended-domain joint-satisfiability witnesses**:
   concrete verification that the curvature and spectral comparison hypotheses hold simultaneously
   across unordered triaxial (`(-5 / 2, -1, -2)`), both biaxial types (`(0, -1, -1)` and
   `(-1, -1, -3 / 2)`), shrunken sphere (`(-1, -1, -1)`), and constant sphere (`(0, 0, 0)`)
   families.

## Main declarations

* `Papers.arxiv_2201_07015.main_theorem_ellipsoid_perturbation`,
  `Papers.arxiv_2201_07015.main_theorem_ellipsoid_perturbation_exists`.
* `Papers.arxiv_2201_07015.main_witness_triaxial_unordered`,
  `Papers.arxiv_2201_07015.main_witness_biaxial_abb_zero`,
  `Papers.arxiv_2201_07015.main_witness_biaxial_aab`,
  `Papers.arxiv_2201_07015.main_witness_sphere_shrunk`,
  `Papers.arxiv_2201_07015.main_witness_sphere_const`.

## Source correspondence

Corresponds to Theorem 3.5 in Section 3.2 of `main.tex`
(`main.tex:481-487`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Manifold Metric Set TauCeti TauCeti.Manifold
open scoped Manifold

namespace Papers.arxiv_2201_07015

/-! ### 1. Coordinate-Permutation Reduction and Main Comparison Theorem -/

section MainTheorem

private lemma ellipsoidWeight_one_add_mul (α β γ ε : ℝ) (i : Fin 3) :
    ellipsoidWeight (1 + α * ε) (1 + β * ε) (1 + γ * ε) i =
      1 + ellipsoidWeight α β γ i * ε := by
  fin_cases i <;> rfl

private lemma exists_perm_ordered_weights (α β γ : ℝ) :
    ∃ (α' β' γ' : ℝ) (σ : Equiv.Perm (Fin 3)),
      γ' ≤ β' ∧ β' ≤ α' ∧
        ∀ k : Fin 3, ellipsoidWeight α β γ (σ k) = ellipsoidWeight α' β' γ' k := by
  rcases le_total β α with hβα | hαβ
  · rcases le_total γ β with hγβ | hβγ
    · exact ⟨α, β, γ, Equiv.refl _, hγβ, hβα, fun k ↦ by fin_cases k <;> rfl⟩
    · rcases le_total γ α with hγα | hαγ
      · exact ⟨α, γ, β, Equiv.swap 1 2, hβγ, hγα, fun k ↦ by fin_cases k <;> rfl⟩
      · let σ : Equiv.Perm (Fin 3) :=
          { toFun := ![2, 0, 1]
            invFun := ![1, 2, 0]
            left_inv := fun k ↦ by fin_cases k <;> rfl
            right_inv := fun k ↦ by fin_cases k <;> rfl }
        exact ⟨γ, α, β, σ, hβα, hαγ, fun k ↦ by fin_cases k <;> rfl⟩
  · rcases le_total γ α with hγα | hαγ
    · exact ⟨β, α, γ, Equiv.swap 0 1, hγα, hαβ, fun k ↦ by fin_cases k <;> rfl⟩
    · rcases le_total γ β with hγβ | hβγ
      · let σ : Equiv.Perm (Fin 3) :=
          { toFun := ![1, 2, 0]
            invFun := ![2, 0, 1]
            left_inv := fun k ↦ by fin_cases k <;> rfl
            right_inv := fun k ↦ by fin_cases k <;> rfl }
        exact ⟨β, γ, α, σ, hαγ, hγβ, fun k ↦ by fin_cases k <;> rfl⟩
      · exact ⟨γ, β, α, Equiv.swap 0 2, hαβ, hβγ, fun k ↦ by fin_cases k <;> rfl⟩

private lemma axes_pos_of_perm_weights {a b c a' b' c' : ℝ} (σ : Equiv.Perm (Fin 3))
    (hσ : ∀ k : Fin 3, ellipsoidWeight a b c (σ k) = ellipsoidWeight a' b' c' k)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    0 < a' ∧ 0 < b' ∧ 0 < c' := by
  have hmem : ∀ i : Fin 3, 0 < ellipsoidWeight a b c i := fun i ↦ by
    fin_cases i <;> assumption
  refine ⟨?_, ?_, ?_⟩
  · rw [← ellipsoidWeight_zero a' b' c', ← hσ 0]; exact hmem (σ 0)
  · rw [← ellipsoidWeight_one a' b' c', ← hσ 1]; exact hmem (σ 1)
  · rw [← ellipsoidWeight_two a' b' c', ← hσ 2]; exact hmem (σ 2)

private lemma perm_weights_symm {a b c a' b' c' : ℝ} (σ : Equiv.Perm (Fin 3))
    (hσ : ∀ k : Fin 3, ellipsoidWeight a b c (σ k) = ellipsoidWeight a' b' c' k) (i : Fin 3) :
    ellipsoidWeight a' b' c' (σ.symm i) = ellipsoidWeight a b c i := by
  have h := hσ (σ.symm i)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

private lemma minGaussianCurvature_ellipsoid_perm {A B C A' B' C' : ℝ}
    {hA : 0 < A} {hB : 0 < B} {hC : 0 < C}
    {hA' : 0 < A'} {hB' : 0 < B'} {hC' : 0 < C'}
    (σ : Equiv.Perm (Fin 3))
    (hσ : ∀ i, ellipsoidWeight A' B' C' (σ i) = ellipsoidWeight A B C i) :
    minGaussianCurvature (𝓡 2) (Ellipsoid hA hB hC) =
      minGaussianCurvature (𝓡 2) (Ellipsoid hA' hB' hC') := by
  let Φ := ellipsoidPermIsometry (hA := hA) (hB := hB) (hC := hC)
    (hA' := hA') (hB' := hB') (hC' := hC') σ hσ
  rw [minGaussianCurvature_def, minGaussianCurvature_def]
  congr 1
  ext r
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨Φ p, gaussianCurvature_eq_of_isometry (𝓡 2) (Ellipsoid hA hB hC) Φ p⟩
  · rintro ⟨q, rfl⟩
    obtain ⟨p, hp⟩ := Φ.toDiffeomorph.surjective q
    refine ⟨p, ?_⟩
    have hp' : Φ p = q := hp
    rw [← hp']
    exact (gaussianCurvature_eq_of_isometry (𝓡 2) (Ellipsoid hA hB hC) Φ p).symm

private lemma main_ordered_case (L : ℕ) {α' β' γ' ε₁ : ℝ} (hε₁ : 0 < ε₁)
    (hγβ : γ' ≤ β') (hβα : β' ≤ α')
    (hcurv : ∀ ε : ℝ, 0 < ε → ε < ε₁ →
      ∃ (hA : 0 < 1 + α' * ε) (hB : 0 < 1 + β' * ε) (hC : 0 < 1 + γ' * ε),
        1 ≤ minGaussianCurvature (𝓡 2) (Ellipsoid hA hB hC)) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      (0 < 1 + α' * ε ∧ 0 < 1 + β' * ε ∧ 0 < 1 + γ' * ε) ∧
      ∀ (hA : 0 < 1 + α' * ε) (hB : 0 < 1 + β' * ε) (hC : 0 < 1 + γ' * ε) (i : ℕ),
        i < (L + 1) ^ 2 →
          laplaceEigenvalue (𝓡 2) UnitSphereTwo i ≤
            laplaceEigenvalue (𝓡 2) (Ellipsoid hA hB hC) i := by
  rcases eq_or_lt_of_le hβα with hβα_eq | hβα_lt
  · rcases eq_or_lt_of_le hγβ with hγβ_eq | hγβ_lt
    · obtain ⟨hA1, hB1, hC1, hK1⟩ := hcurv (ε₁ / 2) (half_pos hε₁) (half_lt_self hε₁)
      have hK1' : 1 ≤ minGaussianCurvature (𝓡 2) (Ellipsoid hA1 hA1 hA1) := by
        rw [minGaussianCurvature_ellipsoid_perm (hA := hA1) (hB := hA1) (hC := hA1)
          (hA' := hA1) (hB' := hB1) (hC' := hC1) (Equiv.refl _)
          (fun k ↦ by fin_cases k <;> simp [hβα_eq, hγβ_eq])]
        exact hK1
      rw [minGaussianCurvature_ellipsoid hA1 hA1 hA1 le_rfl le_rfl] at hK1'
      have hpow : (1 + α' * (ε₁ / 2)) ^ 2 ≤ 1 := by
        have hden : 0 < (1 + α' * (ε₁ / 2)) ^ 2 * (1 + α' * (ε₁ / 2)) ^ 2 := by positivity
        have hmul := (one_le_div hden).mp hK1'
        nlinarith
      have hle1 : 1 + α' * (ε₁ / 2) ≤ 1 := by nlinarith
      have hα0 : α' ≤ 0 := by nlinarith [half_pos hε₁]
      rcases eq_or_lt_of_le hα0 with rfl | hα_lt
      · have hβ0 : β' = 0 := hβα_eq
        have hγ0 : γ' = 0 := hγβ_eq.trans hβα_eq
        refine ⟨1, one_pos, fun ε _ _ ↦ ⟨⟨by simp, by simp [hβ0], by simp [hγ0]⟩,
          fun hA hB hC i _ ↦ ?_⟩⟩
        rw [laplaceEigenvalue_ellipsoid_perm (hA := hA) (hB := hB) (hC := hC)
            (hA' := one_pos) (hB' := one_pos) (hC' := one_pos) (Equiv.refl _)
            (fun k ↦ by fin_cases k <;> simp [hβ0, hγ0]),
          laplaceEigenvalue_ellipsoid_one_one_one]
      · have hε_pos : 0 < -1 / α' := div_pos_of_neg_of_neg (by norm_num) hα_lt
        refine ⟨-1 / α', hε_pos, fun ε hε hlt ↦ ?_⟩
        have hprod : -1 < α' * ε := by
          have h1 := (lt_div_iff_of_neg hα_lt).mp hlt
          linarith
        have hA' : 0 < 1 + α' * ε := by linarith
        have hB' : 0 < 1 + β' * ε := by rw [hβα_eq]; exact hA'
        have hC' : 0 < 1 + γ' * ε := by rw [hγβ_eq, hβα_eq]; exact hA'
        refine ⟨⟨hA', hB', hC'⟩, fun hA hB hC i _ ↦ ?_⟩
        have hle : 1 + α' * ε ≤ 1 := by nlinarith
        have hinv : 1 ≤ (1 + α' * ε)⁻¹ := (one_le_inv₀ hA).mpr hle
        have hsq : 1 ≤ (1 + α' * ε)⁻¹ ^ 2 := by nlinarith
        rw [laplaceEigenvalue_ellipsoid_perm (hA := hA) (hB := hB) (hC := hC)
            (hA' := hA) (hB' := hA) (hC' := hA) (Equiv.refl _)
            (fun k ↦ by fin_cases k <;> simp [hβα_eq, hγβ_eq]),
          laplaceEigenvalue_ellipsoid_self_eq hA i]
        exact le_mul_of_one_le_left (laplaceEigenvalue_nonneg i) hsq
    · have hcurv' : ∀ ε : ℝ, 0 < ε → ε < ε₁ →
          ∃ (hA : 0 < 1 + α' * ε) (hB : 0 < 1 + γ' * ε),
            1 + γ' * ε < 1 + α' * ε ∧
              1 ≤ minGaussianCurvature (𝓡 2) (Ellipsoid hA hA hB) := by
        intro ε hε hlt
        obtain ⟨hA, hB, hC, hK⟩ := hcurv ε hε hlt
        have hK' : 1 ≤ minGaussianCurvature (𝓡 2) (Ellipsoid hA hA hC) := by
          rw [minGaussianCurvature_ellipsoid_perm (hA := hA) (hB := hA) (hC := hC)
            (hA' := hA) (hB' := hB) (hC' := hC) (Equiv.refl _)
            (fun k ↦ by fin_cases k <;> simp [hβα_eq])]
          exact hK
        exact ⟨hA, hC, by nlinarith, hK'⟩
      obtain ⟨ε₀, hε₀, hcomp⟩ := (eaab_laplaceEigenvalue_ge_sphere L hε₁ hcurv').2
      refine ⟨ε₀, hε₀, fun ε hε hlt ↦ ?_⟩
      obtain ⟨⟨hA, hC⟩, hle⟩ := hcomp ε hε hlt
      refine ⟨⟨hA, by rw [hβα_eq]; exact hA, hC⟩, fun hA' hB' hC' i hi ↦ ?_⟩
      rw [laplaceEigenvalue_ellipsoid_perm (hA := hA') (hB := hB') (hC := hC')
          (hA' := hA') (hB' := hA') (hC' := hC') (Equiv.refl _)
          (fun k ↦ by fin_cases k <;> simp [hβα_eq])]
      exact hle hA' hC' i hi
  · rcases eq_or_lt_of_le hγβ with hγβ_eq | hγβ_lt
    · have hcurv' : ∀ ε : ℝ, 0 < ε → ε < ε₁ →
          ∃ (hA : 0 < 1 + α' * ε) (hB : 0 < 1 + β' * ε),
            1 + β' * ε < 1 + α' * ε ∧
              1 ≤ minGaussianCurvature (𝓡 2) (Ellipsoid hA hB hB) := by
        intro ε hε hlt
        obtain ⟨hA, hB, hC, hK⟩ := hcurv ε hε hlt
        have hK' : 1 ≤ minGaussianCurvature (𝓡 2) (Ellipsoid hA hB hB) := by
          rw [minGaussianCurvature_ellipsoid_perm (hA := hA) (hB := hB) (hC := hB)
            (hA' := hA) (hB' := hB) (hC' := hC) (Equiv.refl _)
            (fun k ↦ by fin_cases k <;> simp [hγβ_eq])]
          exact hK
        exact ⟨hA, hB, by nlinarith, hK'⟩
      obtain ⟨ε₀, hε₀, hcomp⟩ := (eabb_laplaceEigenvalue_ge_sphere L hε₁ hcurv').2
      refine ⟨ε₀, hε₀, fun ε hε hlt ↦ ?_⟩
      obtain ⟨⟨hA, hB⟩, hle⟩ := hcomp ε hε hlt
      refine ⟨⟨hA, hB, by rw [hγβ_eq]; exact hB⟩, fun hA' hB' hC' i hi ↦ ?_⟩
      rw [laplaceEigenvalue_ellipsoid_perm (hA := hA') (hB := hB') (hC := hC')
          (hA' := hA') (hB' := hB') (hC' := hB') (Equiv.refl _)
          (fun k ↦ by fin_cases k <;> simp [hγβ_eq])]
      exact hle hA' hB' i hi
    · have hcurv' : ∀ ε : ℝ, 0 < ε → ε < ε₁ →
          ∃ (hA : 0 < 1 + α' * ε) (hB : 0 < 1 + β' * ε) (hC : 0 < 1 + γ' * ε),
            1 + γ' * ε < 1 + β' * ε ∧ 1 + β' * ε < 1 + α' * ε ∧
              1 ≤ minGaussianCurvature (𝓡 2) (Ellipsoid hA hB hC) := by
        intro ε hε hlt
        obtain ⟨hA, hB, hC, hK⟩ := hcurv ε hε hlt
        exact ⟨hA, hB, hC, by nlinarith, by nlinarith, hK⟩
      exact (triM_posDef L hε₁ hcurv').2

/-- **Main eigenvalue comparison theorem for perturbed ellipsoids**:
given `L : ℕ` and any perturbation family `E_{1 + α ε, 1 + β ε, 1 + γ ε}` (without assuming an
ordering on `α, β, γ`) whose Gaussian curvature satisfies `K ≥ 1` everywhere for all `0 < ε < ε₁`,
taking `j = (L + 1)² - 1`, there exists `ε₀ > 0` such that for all `0 ≤ ε < ε₀` and all
`i ≤ j`, `λ_i(S²) ≤ λ_i(E_{1 + α ε, 1 + β ε, 1 + γ ε})`. -/
theorem main_theorem_ellipsoid_perturbation (L : ℕ) (α β γ ε₁ : ℝ) (hε₁ : 0 < ε₁)
    (hcurv : ∀ ε : ℝ, 0 < ε → ε < ε₁ →
      ∃ (hA : 0 < 1 + α * ε) (hB : 0 < 1 + β * ε) (hC : 0 < 1 + γ * ε),
        ∀ p : Ellipsoid hA hB hC, 1 ≤ gaussianCurvature (𝓡 2) (Ellipsoid hA hB hC) p) :
    let j : ℕ := (L + 1) ^ 2 - 1
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 ≤ ε → ε < ε₀ →
      (0 < 1 + α * ε ∧ 0 < 1 + β * ε ∧ 0 < 1 + γ * ε) ∧
      ∀ (hA : 0 < 1 + α * ε) (hB : 0 < 1 + β * ε) (hC : 0 < 1 + γ * ε) (i : ℕ), i ≤ j →
        laplaceEigenvalue (𝓡 2) UnitSphereTwo i ≤
          laplaceEigenvalue (𝓡 2) (Ellipsoid hA hB hC) i := by
  intro j
  obtain ⟨α', β', γ', σ, hγβ, hβα, hσ⟩ := exists_perm_ordered_weights α β γ
  have hcurv' : ∀ ε : ℝ, 0 < ε → ε < ε₁ →
      ∃ (hA' : 0 < 1 + α' * ε) (hB' : 0 < 1 + β' * ε) (hC' : 0 < 1 + γ' * ε),
        1 ≤ minGaussianCurvature (𝓡 2) (Ellipsoid hA' hB' hC') := by
    intro ε hε hlt
    obtain ⟨hA, hB, hC, hK⟩ := hcurv ε hε hlt
    have hσ_eps : ∀ k : Fin 3,
        ellipsoidWeight (1 + α * ε) (1 + β * ε) (1 + γ * ε) (σ k) =
          ellipsoidWeight (1 + α' * ε) (1 + β' * ε) (1 + γ' * ε) k := fun k ↦ by
      rw [ellipsoidWeight_one_add_mul, ellipsoidWeight_one_add_mul, hσ]
    obtain ⟨hA', hB', hC'⟩ := axes_pos_of_perm_weights σ hσ_eps hA hB hC
    refine ⟨hA', hB', hC', ?_⟩
    have hCB' : 1 + γ' * ε ≤ 1 + β' * ε := by nlinarith
    have hBA' : 1 + β' * ε ≤ 1 + α' * ε := by nlinarith
    refine (one_le_gaussianCurvature_ellipsoid_iff hA' hB' hC' hCB' hBA').mp fun q ↦ ?_
    let Φ := ellipsoidPermIsometry (hA := hA') (hB := hB') (hC := hC')
      (hA' := hA) (hB' := hB) (hC' := hC) σ hσ_eps
    have hq := gaussianCurvature_eq_of_isometry (𝓡 2) (Ellipsoid hA' hB' hC') Φ q
    linarith [hK (Φ q)]
  obtain ⟨ε₀, hε₀, hmain'⟩ := main_ordered_case L hε₁ hγβ hβα hcurv'
  refine ⟨ε₀, hε₀, fun ε hε hlt ↦ ?_⟩
  rcases eq_or_lt_of_le hε with rfl | hε_pos
  · refine ⟨⟨by simp, by simp, by simp⟩, fun hA hB hC i _ ↦ ?_⟩
    rw [laplaceEigenvalue_ellipsoid_perm (hA := hA) (hB := hB) (hC := hC)
        (hA' := one_pos) (hB' := one_pos) (hC' := one_pos) (Equiv.refl _)
        (fun k ↦ by fin_cases k <;> simp),
      laplaceEigenvalue_ellipsoid_one_one_one]
  · obtain ⟨⟨hA', hB', hC'⟩, hcomp'⟩ := hmain' ε hε_pos hlt
    have hσ_eps : ∀ k : Fin 3,
        ellipsoidWeight (1 + α * ε) (1 + β * ε) (1 + γ * ε) (σ k) =
          ellipsoidWeight (1 + α' * ε) (1 + β' * ε) (1 + γ' * ε) k := fun k ↦ by
      rw [ellipsoidWeight_one_add_mul, ellipsoidWeight_one_add_mul, hσ]
    have hax := axes_pos_of_perm_weights σ.symm (perm_weights_symm σ hσ_eps) hA' hB' hC'
    refine ⟨hax, fun hA hB hC i hi ↦ ?_⟩
    have hi' : i < (L + 1) ^ 2 := by
      dsimp only [j] at hi
      have hpos : 0 < (L + 1) ^ 2 := by positivity
      omega
    rw [← laplaceEigenvalue_ellipsoid_perm (hA := hA') (hB := hB') (hC := hC')
      (hA' := hA) (hB' := hB) (hC' := hC) σ hσ_eps i]
    exact hcomp' hA' hB' hC' i hi'

/-- **Main eigenvalue comparison theorem for perturbed ellipsoids (existential form)**:
given `L : ℕ` and any perturbation family `E_{1 + α ε, 1 + β ε, 1 + γ ε}` with Gaussian curvature
bounded below by `1` for `0 < ε < ε₁`, there exist `j ≥ (L + 1)² - 1` and `ε₀ > 0` such that
`λ_i(S²) ≤ λ_i(E_{1 + α ε, 1 + β ε, 1 + γ ε})` for all `0 ≤ ε < ε₀` and `i ≤ j`. -/
theorem main_theorem_ellipsoid_perturbation_exists (L : ℕ) (α β γ ε₁ : ℝ) (hε₁ : 0 < ε₁)
    (hcurv : ∀ ε : ℝ, 0 < ε → ε < ε₁ →
      ∃ (hA : 0 < 1 + α * ε) (hB : 0 < 1 + β * ε) (hC : 0 < 1 + γ * ε),
        ∀ p : Ellipsoid hA hB hC, 1 ≤ gaussianCurvature (𝓡 2) (Ellipsoid hA hB hC) p) :
    ∃ j : ℕ, (L + 1) ^ 2 - 1 ≤ j ∧
      ∃ ε₀ > 0, ∀ ε : ℝ, 0 ≤ ε → ε < ε₀ →
        (0 < 1 + α * ε ∧ 0 < 1 + β * ε ∧ 0 < 1 + γ * ε) ∧
        ∀ (hA : 0 < 1 + α * ε) (hB : 0 < 1 + β * ε) (hC : 0 < 1 + γ * ε) (i : ℕ), i ≤ j →
          laplaceEigenvalue (𝓡 2) UnitSphereTwo i ≤
            laplaceEigenvalue (𝓡 2) (Ellipsoid hA hB hC) i :=
  ⟨(L + 1) ^ 2 - 1, le_rfl, main_theorem_ellipsoid_perturbation L α β γ ε₁ hε₁ hcurv⟩

end MainTheorem

/-! ### 2. Intended-Domain Joint-Satisfiability Witnesses -/

section JointSatisfiabilityWitnesses

private lemma curv_witness_pair (L : ℕ) {α β γ ε₁ : ℝ} (hε₁ : 0 < ε₁)
    (hcurv : ∀ ε : ℝ, 0 < ε → ε < ε₁ →
      ∃ (hA : 0 < 1 + α * ε) (hB : 0 < 1 + β * ε) (hC : 0 < 1 + γ * ε),
        ∀ p : Ellipsoid hA hB hC, 1 ≤ gaussianCurvature (𝓡 2) (Ellipsoid hA hB hC) p) :
    (∀ ε : ℝ, 0 < ε → ε < ε₁ →
      ∃ (hA : 0 < 1 + α * ε) (hB : 0 < 1 + β * ε) (hC : 0 < 1 + γ * ε),
        ∀ p : Ellipsoid hA hB hC, 1 ≤ gaussianCurvature (𝓡 2) (Ellipsoid hA hB hC) p) ∧
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 ≤ ε → ε < ε₀ →
      (0 < 1 + α * ε ∧ 0 < 1 + β * ε ∧ 0 < 1 + γ * ε) ∧
      ∀ (hA : 0 < 1 + α * ε) (hB : 0 < 1 + β * ε) (hC : 0 < 1 + γ * ε) (i : ℕ),
        i ≤ (L + 1) ^ 2 - 1 →
          laplaceEigenvalue (𝓡 2) UnitSphereTwo i ≤
            laplaceEigenvalue (𝓡 2) (Ellipsoid hA hB hC) i :=
  ⟨hcurv, main_theorem_ellipsoid_perturbation L α β γ ε₁ hε₁ hcurv⟩

/-- **Unordered triaxial witness (`(-5 / 2, -1, -2)`, `ε₁ = 1 / 4`)**:
jointly satisfies the Gaussian curvature lower bound `K ≥ 1` on `(0, 1 / 4)` and the spectral
comparison conclusion of `main_theorem_ellipsoid_perturbation` for every `L : ℕ`. -/
theorem main_witness_triaxial_unordered (L : ℕ) :
    (∀ ε : ℝ, 0 < ε → ε < (1 / 4 : ℝ) →
      ∃ (hA : 0 < 1 + (-5 / 2 : ℝ) * ε) (hB : 0 < 1 + (-1 : ℝ) * ε)
          (hC : 0 < 1 + (-2 : ℝ) * ε),
        ∀ p : Ellipsoid hA hB hC, 1 ≤ gaussianCurvature (𝓡 2) (Ellipsoid hA hB hC) p) ∧
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 ≤ ε → ε < ε₀ →
      (0 < 1 + (-5 / 2 : ℝ) * ε ∧ 0 < 1 + (-1 : ℝ) * ε ∧ 0 < 1 + (-2 : ℝ) * ε) ∧
      ∀ (hA : 0 < 1 + (-5 / 2 : ℝ) * ε) (hB : 0 < 1 + (-1 : ℝ) * ε)
          (hC : 0 < 1 + (-2 : ℝ) * ε) (i : ℕ),
        i ≤ (L + 1) ^ 2 - 1 →
          laplaceEigenvalue (𝓡 2) UnitSphereTwo i ≤
            laplaceEigenvalue (𝓡 2) (Ellipsoid hA hB hC) i := by
  refine curv_witness_pair L (by norm_num) fun ε hε hlt ↦ ?_
  have htri := (curvature_perturbed_triaxial_iff (α := -1) (β := -2) (γ := -5 / 2) hε).mpr
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by linarith⟩
  obtain ⟨hA', hB', hC', hCB', hBA', hK'⟩ := htri
  let σ : Equiv.Perm (Fin 3) :=
    { toFun := ![2, 0, 1]
      invFun := ![1, 2, 0]
      left_inv := fun k ↦ by fin_cases k <;> rfl
      right_inv := fun k ↦ by fin_cases k <;> rfl }
  have hσ_eps : ∀ k : Fin 3,
      ellipsoidWeight (1 + (-1 : ℝ) * ε) (1 + (-2 : ℝ) * ε) (1 + (-5 / 2 : ℝ) * ε) (σ k) =
        ellipsoidWeight (1 + (-5 / 2 : ℝ) * ε) (1 + (-1 : ℝ) * ε) (1 + (-2 : ℝ) * ε) k :=
    fun k ↦ by fin_cases k <;> simp [σ]
  obtain ⟨hA, hB, hC⟩ := axes_pos_of_perm_weights σ hσ_eps hA' hB' hC'
  refine ⟨hA, hB, hC, fun p ↦ ?_⟩
  let Φ := ellipsoidPermIsometry (hA := hA) (hB := hB) (hC := hC)
    (hA' := hA') (hB' := hB') (hC' := hC') σ hσ_eps
  have hp := gaussianCurvature_eq_of_isometry (𝓡 2) (Ellipsoid hA hB hC) Φ p
  have hpt := (one_le_gaussianCurvature_ellipsoid_iff hA' hB' hC' hCB'.le hBA'.le).mpr hK' (Φ p)
  linarith

/-- **Biaxial `E_{A,B,B}` (`α = 0 > β`) witness (`(0, -1, -1)`, `ε₁ = 1 / 2`)**:
jointly satisfies `K ≥ 1` on `(0, 1 / 2)` (at the boundary `α = 0`) and the spectral comparison
conclusion of `main_theorem_ellipsoid_perturbation` for every `L : ℕ`. -/
theorem main_witness_biaxial_abb_zero (L : ℕ) :
    (∀ ε : ℝ, 0 < ε → ε < (1 / 2 : ℝ) →
      ∃ (hA : 0 < 1 + (0 : ℝ) * ε) (hB : 0 < 1 + (-1 : ℝ) * ε)
          (hC : 0 < 1 + (-1 : ℝ) * ε),
        ∀ p : Ellipsoid hA hB hC, 1 ≤ gaussianCurvature (𝓡 2) (Ellipsoid hA hB hC) p) ∧
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 ≤ ε → ε < ε₀ →
      (0 < 1 + (0 : ℝ) * ε ∧ 0 < 1 + (-1 : ℝ) * ε ∧ 0 < 1 + (-1 : ℝ) * ε) ∧
      ∀ (hA : 0 < 1 + (0 : ℝ) * ε) (hB : 0 < 1 + (-1 : ℝ) * ε)
          (hC : 0 < 1 + (-1 : ℝ) * ε) (i : ℕ),
        i ≤ (L + 1) ^ 2 - 1 →
          laplaceEigenvalue (𝓡 2) UnitSphereTwo i ≤
            laplaceEigenvalue (𝓡 2) (Ellipsoid hA hB hC) i := by
  refine curv_witness_pair L (by norm_num) fun ε hε hlt ↦ ?_
  have habb := (curvature_perturbed_abb_iff_sharp (α := 0) (β := -1) hε).mpr
    ⟨le_rfl, by norm_num, by linarith⟩
  obtain ⟨hA, hB, hBA, hK⟩ := habb
  refine ⟨hA, hB, hB, fun p ↦ ?_⟩
  exact (one_le_gaussianCurvature_ellipsoid_iff hA hB hB le_rfl hBA.le).mpr hK p

/-- **Biaxial `E_{A,A,B}` witness (`(-1, -1, -3 / 2)`, `ε₁ = 1 / 2`)**:
jointly satisfies `K ≥ 1` on `(0, 1 / 2)` and the spectral comparison conclusion of
`main_theorem_ellipsoid_perturbation` for every `L : ℕ`. -/
theorem main_witness_biaxial_aab (L : ℕ) :
    (∀ ε : ℝ, 0 < ε → ε < (1 / 2 : ℝ) →
      ∃ (hA : 0 < 1 + (-1 : ℝ) * ε) (hB : 0 < 1 + (-1 : ℝ) * ε)
          (hC : 0 < 1 + (-3 / 2 : ℝ) * ε),
        ∀ p : Ellipsoid hA hB hC, 1 ≤ gaussianCurvature (𝓡 2) (Ellipsoid hA hB hC) p) ∧
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 ≤ ε → ε < ε₀ →
      (0 < 1 + (-1 : ℝ) * ε ∧ 0 < 1 + (-1 : ℝ) * ε ∧ 0 < 1 + (-3 / 2 : ℝ) * ε) ∧
      ∀ (hA : 0 < 1 + (-1 : ℝ) * ε) (hB : 0 < 1 + (-1 : ℝ) * ε)
          (hC : 0 < 1 + (-3 / 2 : ℝ) * ε) (i : ℕ),
        i ≤ (L + 1) ^ 2 - 1 →
          laplaceEigenvalue (𝓡 2) UnitSphereTwo i ≤
            laplaceEigenvalue (𝓡 2) (Ellipsoid hA hB hC) i := by
  refine curv_witness_pair L (by norm_num) fun ε hε hlt ↦ ?_
  have haab := (curvature_perturbed_aab_iff (α := -1) (β := -3 / 2) hε).mpr
    ⟨by norm_num, by norm_num, by norm_num, by linarith⟩
  obtain ⟨hA, hC, hCA, hK⟩ := haab
  refine ⟨hA, hA, hC, fun p ↦ ?_⟩
  exact (one_le_gaussianCurvature_ellipsoid_iff hA hA hC hCA.le le_rfl).mpr hK p

/-- **Shrunken-sphere witness (`(-1, -1, -1)`, `ε₁ = 1 / 2`)**:
jointly satisfies `K ≥ 1` on `(0, 1 / 2)` and the spectral comparison conclusion of
`main_theorem_ellipsoid_perturbation` for every `L : ℕ`. -/
theorem main_witness_sphere_shrunk (L : ℕ) :
    (∀ ε : ℝ, 0 < ε → ε < (1 / 2 : ℝ) →
      ∃ (hA : 0 < 1 + (-1 : ℝ) * ε) (hB : 0 < 1 + (-1 : ℝ) * ε)
          (hC : 0 < 1 + (-1 : ℝ) * ε),
        ∀ p : Ellipsoid hA hB hC, 1 ≤ gaussianCurvature (𝓡 2) (Ellipsoid hA hB hC) p) ∧
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 ≤ ε → ε < ε₀ →
      (0 < 1 + (-1 : ℝ) * ε ∧ 0 < 1 + (-1 : ℝ) * ε ∧ 0 < 1 + (-1 : ℝ) * ε) ∧
      ∀ (hA : 0 < 1 + (-1 : ℝ) * ε) (hB : 0 < 1 + (-1 : ℝ) * ε)
          (hC : 0 < 1 + (-1 : ℝ) * ε) (i : ℕ),
        i ≤ (L + 1) ^ 2 - 1 →
          laplaceEigenvalue (𝓡 2) UnitSphereTwo i ≤
            laplaceEigenvalue (𝓡 2) (Ellipsoid hA hB hC) i := by
  refine curv_witness_pair L (by norm_num) fun ε _ hlt ↦ ?_
  have hA : 0 < 1 + (-1 : ℝ) * ε := by linarith
  refine ⟨hA, hA, hA, fun p ↦ ?_⟩
  have hk : 1 ≤ minGaussianCurvature (𝓡 2) (Ellipsoid hA hA hA) := by
    rw [minGaussianCurvature_ellipsoid hA hA hA le_rfl le_rfl,
      one_le_div (by positivity : 0 < (1 + (-1 : ℝ) * ε) ^ 2 * (1 + (-1 : ℝ) * ε) ^ 2)]
    have hle : 1 + (-1 : ℝ) * ε ≤ 1 := by linarith
    have hsq : (1 + (-1 : ℝ) * ε) ^ 2 ≤ 1 := by nlinarith
    nlinarith
  exact (one_le_gaussianCurvature_ellipsoid_iff hA hA hA le_rfl le_rfl).mpr hk p

/-- **Constant-sphere witness (`(0, 0, 0)`, `ε₁ = 1`)**:
jointly satisfies `K = 1 ≥ 1` on `(0, 1)` and the spectral comparison conclusion of
`main_theorem_ellipsoid_perturbation` for every `L : ℕ`. -/
theorem main_witness_sphere_const (L : ℕ) :
    (∀ ε : ℝ, 0 < ε → ε < (1 : ℝ) →
      ∃ (hA : 0 < 1 + (0 : ℝ) * ε) (hB : 0 < 1 + (0 : ℝ) * ε) (hC : 0 < 1 + (0 : ℝ) * ε),
        ∀ p : Ellipsoid hA hB hC, 1 ≤ gaussianCurvature (𝓡 2) (Ellipsoid hA hB hC) p) ∧
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 ≤ ε → ε < ε₀ →
      (0 < 1 + (0 : ℝ) * ε ∧ 0 < 1 + (0 : ℝ) * ε ∧ 0 < 1 + (0 : ℝ) * ε) ∧
      ∀ (hA : 0 < 1 + (0 : ℝ) * ε) (hB : 0 < 1 + (0 : ℝ) * ε) (hC : 0 < 1 + (0 : ℝ) * ε)
          (i : ℕ),
        i ≤ (L + 1) ^ 2 - 1 →
          laplaceEigenvalue (𝓡 2) UnitSphereTwo i ≤
            laplaceEigenvalue (𝓡 2) (Ellipsoid hA hB hC) i := by
  refine curv_witness_pair L one_pos fun ε _ _ ↦ ?_
  have hA : 0 < 1 + (0 : ℝ) * ε := by simp
  refine ⟨hA, hA, hA, fun p ↦ ?_⟩
  have hbd := (gaussianCurvature_ellipsoid_bounds hA hA hA le_rfl le_rfl p).1
  have h1 : (1 + (0 : ℝ) * ε) ^ 2 / ((1 + (0 : ℝ) * ε) ^ 2 * (1 + (0 : ℝ) * ε) ^ 2) = 1 := by
    simp
  linarith

end JointSatisfiabilityWitnesses

end Papers.arxiv_2201_07015
