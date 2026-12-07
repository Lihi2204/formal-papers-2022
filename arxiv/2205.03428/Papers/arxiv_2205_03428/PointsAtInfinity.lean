module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alessandro Podo and Filippo Revello, "Integer solutions to the anomaly equations for a class of
chiral gauge theories", arXiv:2205.03428 (v3), https://arxiv.org/abs/2205.03428. Original paper
copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.NumberTheory.QuadraticForm.TernaryDiagonal.Holzer
public import Papers.arxiv_2205_03428.ConcreteReps
public import Papers.arxiv_2205_03428.AdjointRep

/-!
# Points at Infinity (`W = 0`) for Three-Flavor Chiral Gauge Theories

Formalizes Section 3.2.1 (`\label{eq:W0}`–`\label{eq:int}`, lines 291–304) and Appendix A
(`\label{app:A}`, lines 769–808, Cases 1, 2, and 3) of Podo and Revello (`arXiv:2205.03428v3`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2205_03428.threeFlavorInfinityConic`: ternary quadratic form
  for points at infinity `W = p₁ - q₁ = 0` in coordinates `X = p₁ + q₁`, `Y = p₂ - q₂`,
  `Z = p₃ - q₃`.
- `Papers.arxiv_2205_03428.threeFlavor_W0_iff_anomalyCancelled`: equivalence between
  three-flavor anomaly cancellation with `p₁ = q₁`, `X ≠ 0`, `D₂₃ ≠ 0` and the linear
  eliminations together with vanishing of `threeFlavorInfinityConic`.
- `Papers.arxiv_2205_03428.threeFlavor_W0_same_sign_no_solution`: absence of nontrivial points
  at infinity when the `X^2`, `Y^2`, `Z^2` coefficients share the same sign.
- `Papers.arxiv_2205_03428.mordell_conic_bounded`,
  `Papers.arxiv_2205_03428.mordell_conic_bounded_iff_box`,
  `Papers.arxiv_2205_03428.hasNontrivialConicSol`,
  `Papers.arxiv_2205_03428.hasNontrivialConicSol_eq_true_iff`: 1:1 recalls of Holzer's
  theorem (`PaperLib.NumberTheory.QuadraticForm.TernaryDiagonal.Holzer`, Mordell Ch. 7,
  Theorem 5) and finite-step decidability.
- `Papers.arxiv_2205_03428.hasNontrivialInfinityPoint`,
  `Papers.arxiv_2205_03428.hasNontrivialInfinityPoint_eq_true_iff`: finite-step decision
  procedure for nontrivial integer solvability of `threeFlavorInfinityConic = 0`.
- `Papers.arxiv_2205_03428.su3_case1_no_nontrivial_solution`: Appendix A Case 1 (`SU(3)`,
  representations `3 ⊕ 6 ⊕ 1`), conic `8 X^2 + 10 Y^2 + 15 Z^2 = 0`, no nontrivial integer
  solution.
- `Papers.arxiv_2205_03428.su4Case2_sound`, `Papers.arxiv_2205_03428.su4Case2_complete`,
  `Papers.arxiv_2205_03428.su4Case2_iff`, `Papers.arxiv_2205_03428.su4Case2P`,
  `Papers.arxiv_2205_03428.su4Case2Q`,
  `Papers.arxiv_2205_03428.su4Case2_infinite_primitive_chiral_solutions`: Appendix A Case 2
  (`SU(4)`, representations `4 ⊕ 1 ⊕ 6`), conic `3 X^2 - 4 Y^2 - 12 Z^2 = 0`, soundness and
  completeness of the integer parametrization from `(X₀, Y₀, Z₀) = (2, 0, 1)`, and an infinite
  injective family of primitive chiral `W = 0` anomaly-free charge assignments.
- `Papers.arxiv_2205_03428.su5_case3_no_nontrivial_solution`: Appendix A Case 3 (`SU(5)`,
  representations `10 ⊕ 5 ⊕ 24`), conic `525 X^2 - 2366 Y^2 - 2028 Z^2 = 0`, unconditional
  proof of no nontrivial integer solution via 13-adic and 2-adic infinite descent.

## Source correspondence

- `integers.tex`, Section 3.2.1 (lines 291–304) and Appendix A (`\label{app:A}`, lines 769–808).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_03428

open scoped BigOperators

/-! ### Section 3.2.1: Points at infinity (`W = 0`) for `ν = 3` -/

/-- Homogeneous quadratic form (`\label{eq:W0}`, eq. 293) governing points at infinity
`W = p₁ - q₁ = 0` for three-flavor (`ν = 3`) anomaly cancellation in coordinates `X = p₁ + q₁`,
`Y = p₂ - q₂`, `Z = p₃ - q₃`:
`X^2 * (d₁ * D₂₃^3 + d₂ * D₃₁^3 + d₃ * D₁₂^3) + 3 * D₂₃^2 * (Y^2 * d₂ * D₃₁ + Z^2 * d₃ * D₁₂)`,
where `D₂₃ = d₂ * T₃ - d₃ * T₂`, `D₃₁ = d₃ * T₁ - d₁ * T₃`, and `D₁₂ = d₁ * T₂ - d₂ * T₁`. -/
@[expose] def threeFlavorInfinityConic (d₁ T₁ d₂ T₂ d₃ T₃ X Y Z : ℤ) : ℤ :=
  let D₂₃ := d₂ * T₃ - d₃ * T₂
  let D₃₁ := d₃ * T₁ - d₁ * T₃
  let D₁₂ := d₁ * T₂ - d₂ * T₁
  X ^ 2 * (d₁ * D₂₃ ^ 3 + d₂ * D₃₁ ^ 3 + d₃ * D₁₂ ^ 3) +
    3 * D₂₃ ^ 2 * (Y ^ 2 * d₂ * D₃₁ + Z ^ 2 * d₃ * D₁₂)

@[simp, grind =]
theorem threeFlavorInfinityConic_apply (d₁ T₁ d₂ T₂ d₃ T₃ X Y Z : ℤ) :
    threeFlavorInfinityConic d₁ T₁ d₂ T₂ d₃ T₃ X Y Z =
      X ^ 2 * (d₁ * (d₂ * T₃ - d₃ * T₂) ^ 3 + d₂ * (d₃ * T₁ - d₁ * T₃) ^ 3 +
        d₃ * (d₁ * T₂ - d₂ * T₁) ^ 3) +
      3 * (d₂ * T₃ - d₃ * T₂) ^ 2 *
        (Y ^ 2 * d₂ * (d₃ * T₁ - d₁ * T₃) + Z ^ 2 * d₃ * (d₁ * T₂ - d₂ * T₁)) :=
  rfl

private lemma threeFlavor_W0_linear_and_cubic (d₁ T₁ d₂ T₂ d₃ T₃ p₁ p₂ p₃ q₁ q₂ q₃ : ℤ)
    (hW : p₁ = q₁)
    (hlin₂ : (p₂ + q₂) * (d₂ * T₃ - d₃ * T₂) = (d₃ * T₁ - d₁ * T₃) * (p₁ + q₁))
    (hlin₃ : (p₃ + q₃) * (d₂ * T₃ - d₃ * T₂) = (d₁ * T₂ - d₂ * T₁) * (p₁ + q₁)) :
    ((p₁ + q₁) * T₁ + (p₂ + q₂) * T₂ + (p₃ + q₃) * T₃) * (d₂ * T₃ - d₃ * T₂) = 0 ∧
    ((p₁ + q₁) * d₁ + (p₂ + q₂) * d₂ + (p₃ + q₃) * d₃) * (d₂ * T₃ - d₃ * T₂) = 0 ∧
    4 * (d₂ * T₃ - d₃ * T₂) ^ 3 *
      ((p₁ ^ 3 + q₁ ^ 3) * d₁ + (p₂ ^ 3 + q₂ ^ 3) * d₂ + (p₃ ^ 3 + q₃ ^ 3) * d₃) =
      (p₁ + q₁) * threeFlavorInfinityConic d₁ T₁ d₂ T₂ d₃ T₃ (p₁ + q₁) (p₂ - q₂) (p₃ - q₃) := by
  set D₂₃ := d₂ * T₃ - d₃ * T₂
  set D₃₁ := d₃ * T₁ - d₁ * T₃
  set D₁₂ := d₁ * T₂ - d₂ * T₁
  refine ⟨?_, ?_, ?_⟩
  · calc
      ((p₁ + q₁) * T₁ + (p₂ + q₂) * T₂ + (p₃ + q₃) * T₃) * D₂₃
        = (p₁ + q₁) * T₁ * D₂₃ + ((p₂ + q₂) * D₂₃) * T₂ + ((p₃ + q₃) * D₂₃) * T₃ := by ring
      _ = (p₁ + q₁) * T₁ * D₂₃ + (D₃₁ * (p₁ + q₁)) * T₂ + (D₁₂ * (p₁ + q₁)) * T₃ := by
          rw [hlin₂, hlin₃]
      _ = 0 := by dsimp only [D₂₃, D₃₁, D₁₂]; ring
  · calc
      ((p₁ + q₁) * d₁ + (p₂ + q₂) * d₂ + (p₃ + q₃) * d₃) * D₂₃
        = (p₁ + q₁) * d₁ * D₂₃ + ((p₂ + q₂) * D₂₃) * d₂ + ((p₃ + q₃) * D₂₃) * d₃ := by ring
      _ = (p₁ + q₁) * d₁ * D₂₃ + (D₃₁ * (p₁ + q₁)) * d₂ + (D₁₂ * (p₁ + q₁)) * d₃ := by
          rw [hlin₂, hlin₃]
      _ = 0 := by dsimp only [D₂₃, D₃₁, D₁₂]; ring
  · have h1 : 4 * D₂₃ ^ 3 * ((p₁ ^ 3 + q₁ ^ 3) * d₁) =
        (p₁ + q₁) * ((p₁ + q₁) ^ 2 * (d₁ * D₂₃ ^ 3)) := by
      rw [hW]; ring
    have h2 : 4 * D₂₃ ^ 3 * ((p₂ ^ 3 + q₂ ^ 3) * d₂) =
        (p₁ + q₁) * ((p₁ + q₁) ^ 2 * (d₂ * D₃₁ ^ 3) +
          3 * D₂₃ ^ 2 * ((p₂ - q₂) ^ 2 * d₂ * D₃₁)) := by
      have hid : 4 * (p₂ ^ 3 + q₂ ^ 3) = (p₂ + q₂) ^ 3 + 3 * (p₂ + q₂) * (p₂ - q₂) ^ 2 := by ring
      calc
        4 * D₂₃ ^ 3 * ((p₂ ^ 3 + q₂ ^ 3) * d₂)
          = ((p₂ + q₂) * D₂₃) ^ 3 * d₂ +
              3 * ((p₂ + q₂) * D₂₃) * (p₂ - q₂) ^ 2 * d₂ * D₂₃ ^ 2 := by
            linear_combination D₂₃ ^ 3 * d₂ * hid
        _ = (D₃₁ * (p₁ + q₁)) ^ 3 * d₂ +
              3 * (D₃₁ * (p₁ + q₁)) * (p₂ - q₂) ^ 2 * d₂ * D₂₃ ^ 2 := by rw [hlin₂]
        _ = (p₁ + q₁) * ((p₁ + q₁) ^ 2 * (d₂ * D₃₁ ^ 3) +
              3 * D₂₃ ^ 2 * ((p₂ - q₂) ^ 2 * d₂ * D₃₁)) := by ring
    have h3 : 4 * D₂₃ ^ 3 * ((p₃ ^ 3 + q₃ ^ 3) * d₃) =
        (p₁ + q₁) * ((p₁ + q₁) ^ 2 * (d₃ * D₁₂ ^ 3) +
          3 * D₂₃ ^ 2 * ((p₃ - q₃) ^ 2 * d₃ * D₁₂)) := by
      have hid : 4 * (p₃ ^ 3 + q₃ ^ 3) = (p₃ + q₃) ^ 3 + 3 * (p₃ + q₃) * (p₃ - q₃) ^ 2 := by ring
      calc
        4 * D₂₃ ^ 3 * ((p₃ ^ 3 + q₃ ^ 3) * d₃)
          = ((p₃ + q₃) * D₂₃) ^ 3 * d₃ +
              3 * ((p₃ + q₃) * D₂₃) * (p₃ - q₃) ^ 2 * d₃ * D₂₃ ^ 2 := by
            linear_combination D₂₃ ^ 3 * d₃ * hid
        _ = (D₁₂ * (p₁ + q₁)) ^ 3 * d₃ +
              3 * (D₁₂ * (p₁ + q₁)) * (p₃ - q₃) ^ 2 * d₃ * D₂₃ ^ 2 := by rw [hlin₃]
        _ = (p₁ + q₁) * ((p₁ + q₁) ^ 2 * (d₃ * D₁₂ ^ 3) +
              3 * D₂₃ ^ 2 * ((p₃ - q₃) ^ 2 * d₃ * D₁₂)) := by ring
    calc
      4 * D₂₃ ^ 3 * ((p₁ ^ 3 + q₁ ^ 3) * d₁ + (p₂ ^ 3 + q₂ ^ 3) * d₂ + (p₃ ^ 3 + q₃ ^ 3) * d₃)
        = 4 * D₂₃ ^ 3 * ((p₁ ^ 3 + q₁ ^ 3) * d₁) + 4 * D₂₃ ^ 3 * ((p₂ ^ 3 + q₂ ^ 3) * d₂) +
            4 * D₂₃ ^ 3 * ((p₃ ^ 3 + q₃ ^ 3) * d₃) := by ring
      _ = (p₁ + q₁) * threeFlavorInfinityConic d₁ T₁ d₂ T₂ d₃ T₃
            (p₁ + q₁) (p₂ - q₂) (p₃ - q₃) := by
          rw [h1, h2, h3, threeFlavorInfinityConic_apply]
          dsimp only [D₂₃, D₃₁, D₁₂]
          ring

/-- Exact equivalence (`\label{eq:W0}`, eqs. 228–231, 291–295) between three-flavor anomaly
cancellation at `p₁ = q₁` (`W = 0`) with `p₁ + q₁ ≠ 0` and `D₂₃ ≠ 0`, and the two linear
eliminations together with vanishing of `threeFlavorInfinityConic`. -/
theorem threeFlavor_W0_iff_anomalyCancelled {d₁ T₁ d₂ T₂ d₃ T₃ p₁ p₂ p₃ q₁ q₂ q₃ : ℤ}
    (hD₂₃ : d₂ * T₃ - d₃ * T₂ ≠ 0) (hW : p₁ = q₁) (hX : p₁ + q₁ ≠ 0) :
    IsAnomalyCancelled ![d₁, d₂, d₃] ![T₁, T₂, T₃] ![p₁, p₂, p₃] ![q₁, q₂, q₃] ↔
      (p₂ + q₂) * (d₂ * T₃ - d₃ * T₂) = (d₃ * T₁ - d₁ * T₃) * (p₁ + q₁) ∧
      (p₃ + q₃) * (d₂ * T₃ - d₃ * T₂) = (d₁ * T₂ - d₂ * T₁) * (p₁ + q₁) ∧
      threeFlavorInfinityConic d₁ T₁ d₂ T₂ d₃ T₃ (p₁ + q₁) (p₂ - q₂) (p₃ - q₃) = 0 := by
  rw [isAnomalyCancelled_def]
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ]
  constructor
  · rintro ⟨hT, hd, hcub⟩
    have hlin₂ : (p₂ + q₂) * (d₂ * T₃ - d₃ * T₂) = (d₃ * T₁ - d₁ * T₃) * (p₁ + q₁) := by
      have hid : (p₂ + q₂) * (d₂ * T₃ - d₃ * T₂) - (d₃ * T₁ - d₁ * T₃) * (p₁ + q₁) =
          ((p₁ + q₁) * d₁ + (p₂ + q₂) * d₂ + (p₃ + q₃) * d₃) * T₃ -
          ((p₁ + q₁) * T₁ + (p₂ + q₂) * T₂ + (p₃ + q₃) * T₃) * d₃ := by ring
      rw [hd, hT] at hid
      linarith
    have hlin₃ : (p₃ + q₃) * (d₂ * T₃ - d₃ * T₂) = (d₁ * T₂ - d₂ * T₁) * (p₁ + q₁) := by
      have hid : (p₃ + q₃) * (d₂ * T₃ - d₃ * T₂) - (d₁ * T₂ - d₂ * T₁) * (p₁ + q₁) =
          ((p₁ + q₁) * T₁ + (p₂ + q₂) * T₂ + (p₃ + q₃) * T₃) * d₂ -
          ((p₁ + q₁) * d₁ + (p₂ + q₂) * d₂ + (p₃ + q₃) * d₃) * T₂ := by ring
      rw [hT, hd] at hid
      linarith
    have h3 := (threeFlavor_W0_linear_and_cubic d₁ T₁ d₂ T₂ d₃ T₃ p₁ p₂ p₃ q₁ q₂ q₃
      hW hlin₂ hlin₃).2.2
    rw [hcub, mul_zero] at h3
    exact ⟨hlin₂, hlin₃, (mul_eq_zero.mp h3.symm).resolve_left hX⟩
  · rintro ⟨hlin₂, hlin₃, hconic⟩
    obtain ⟨h1, h2, h3⟩ :=
      threeFlavor_W0_linear_and_cubic d₁ T₁ d₂ T₂ d₃ T₃ p₁ p₂ p₃ q₁ q₂ q₃ hW hlin₂ hlin₃
    refine ⟨(mul_eq_zero.mp h1).resolve_right hD₂₃, (mul_eq_zero.mp h2).resolve_right hD₂₃, ?_⟩
    rw [hconic, mul_zero] at h3
    have h4D : (4 : ℤ) * (d₂ * T₃ - d₃ * T₂) ^ 3 ≠ 0 := by positivity
    exact (mul_eq_zero.mp h3).resolve_left h4D

/-- Any zero of `threeFlavorInfinityConic` together with the linear eliminations yields
anomaly-cancelled charges `(p_i, q_i)` with `p₁ = q₁` (`W = 0`). -/
theorem threeFlavor_W0_imp_anomalyCancelled {d₁ T₁ d₂ T₂ d₃ T₃ p₁ p₂ p₃ q₁ q₂ q₃ : ℤ}
    (hD₂₃ : d₂ * T₃ - d₃ * T₂ ≠ 0) (hW : p₁ = q₁) (hX : p₁ + q₁ ≠ 0)
    (hlin₂ : (p₂ + q₂) * (d₂ * T₃ - d₃ * T₂) = (d₃ * T₁ - d₁ * T₃) * (p₁ + q₁))
    (hlin₃ : (p₃ + q₃) * (d₂ * T₃ - d₃ * T₂) = (d₁ * T₂ - d₂ * T₁) * (p₁ + q₁))
    (hconic : threeFlavorInfinityConic d₁ T₁ d₂ T₂ d₃ T₃ (p₁ + q₁) (p₂ - q₂) (p₃ - q₃) = 0) :
    IsAnomalyCancelled ![d₁, d₂, d₃] ![T₁, T₂, T₃] ![p₁, p₂, p₃] ![q₁, q₂, q₃] :=
  (threeFlavor_W0_iff_anomalyCancelled hD₂₃ hW hX).mpr ⟨hlin₂, hlin₃, hconic⟩

/-- Constructive lift from any integer point `(X, Y, Z)` on `threeFlavorInfinityConic = 0` to
integer anomaly-free charges `(p_i, q_i)` with `p₁ = q₁`. -/
theorem threeFlavor_W0_charges_of_conic {d₁ T₁ d₂ T₂ d₃ T₃ X Y Z : ℤ}
    (hD₂₃ : d₂ * T₃ - d₃ * T₂ ≠ 0)
    (hconic : threeFlavorInfinityConic d₁ T₁ d₂ T₂ d₃ T₃ X Y Z = 0) :
    let D₂₃ := d₂ * T₃ - d₃ * T₂
    let D₃₁ := d₃ * T₁ - d₁ * T₃
    let D₁₂ := d₁ * T₂ - d₂ * T₁
    IsAnomalyCancelled ![d₁, d₂, d₃] ![T₁, T₂, T₃]
      ![D₂₃ * X, D₃₁ * X + D₂₃ * Y, D₁₂ * X + D₂₃ * Z]
      ![D₂₃ * X, D₃₁ * X - D₂₃ * Y, D₁₂ * X - D₂₃ * Z] := by
  dsimp only
  set D₂₃ := d₂ * T₃ - d₃ * T₂
  set D₃₁ := d₃ * T₁ - d₁ * T₃
  set D₁₂ := d₁ * T₂ - d₂ * T₁
  by_cases hX0 : X = 0
  · subst hX0
    rw [isAnomalyCancelled_def]
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Matrix.cons_val_succ]
    refine ⟨by ring, by ring, by ring⟩
  · have hX : D₂₃ * X + D₂₃ * X ≠ 0 := by
      have : D₂₃ * X + D₂₃ * X = 2 * D₂₃ * X := by ring
      rw [this]
      exact mul_ne_zero (mul_ne_zero (by norm_num) hD₂₃) hX0
    refine threeFlavor_W0_imp_anomalyCancelled hD₂₃ rfl hX (by ring) (by ring) ?_
    have hX2 : D₂₃ * X + D₂₃ * X = 2 * D₂₃ * X := by ring
    have hY2 : (D₃₁ * X + D₂₃ * Y) - (D₃₁ * X - D₂₃ * Y) = 2 * D₂₃ * Y := by ring
    have hZ2 : (D₁₂ * X + D₂₃ * Z) - (D₁₂ * X - D₂₃ * Z) = 2 * D₂₃ * Z := by ring
    rw [hX2, hY2, hZ2]
    calc
      threeFlavorInfinityConic d₁ T₁ d₂ T₂ d₃ T₃ (2 * D₂₃ * X) (2 * D₂₃ * Y) (2 * D₂₃ * Z)
        = 4 * D₂₃ ^ 2 * threeFlavorInfinityConic d₁ T₁ d₂ T₂ d₃ T₃ X Y Z := by
            simp only [threeFlavorInfinityConic_apply, D₂₃]
            ring
      _ = 0 := by rw [hconic, mul_zero]

/-- Section 3.2.1 (lines 296–297): if `d₂, d₃ > 0`, `D₂₃ ≠ 0`, `D₁₂ * D₃₁ > 0`, and the `X^2`
coefficient `d₁ D₂₃^3 + d₂ D₃₁^3 + d₃ D₁₂^3` has the same strict sign as `D₁₂` and `D₃₁`, then
`threeFlavorInfinityConic = 0` admits only the trivial solution `(X, Y, Z) = (0, 0, 0)`. -/
theorem threeFlavor_W0_same_sign_no_solution {d₁ T₁ d₂ T₂ d₃ T₃ X Y Z : ℤ}
    (hd₂ : 0 < d₂) (hd₃ : 0 < d₃)
    (hD₂₃ : d₂ * T₃ - d₃ * T₂ ≠ 0)
    (hsign : 0 < (d₁ * T₂ - d₂ * T₁) * (d₃ * T₁ - d₁ * T₃))
    (hA : 0 < (d₁ * (d₂ * T₃ - d₃ * T₂) ^ 3 + d₂ * (d₃ * T₁ - d₁ * T₃) ^ 3 +
      d₃ * (d₁ * T₂ - d₂ * T₁) ^ 3) * (d₁ * T₂ - d₂ * T₁))
    (hconic : threeFlavorInfinityConic d₁ T₁ d₂ T₂ d₃ T₃ X Y Z = 0) :
    X = 0 ∧ Y = 0 ∧ Z = 0 := by
  set D₂₃ := d₂ * T₃ - d₃ * T₂
  set D₃₁ := d₃ * T₁ - d₁ * T₃
  set D₁₂ := d₁ * T₂ - d₂ * T₁
  set A := d₁ * D₂₃ ^ 3 + d₂ * D₃₁ ^ 3 + d₃ * D₁₂ ^ 3
  set B := 3 * D₂₃ ^ 2 * d₂ * D₃₁
  set C := 3 * D₂₃ ^ 2 * d₃ * D₁₂
  have hD₂₃_sq : 0 < D₂₃ ^ 2 := sq_pos_of_ne_zero hD₂₃
  have hB_coeff : 0 < 3 * D₂₃ ^ 2 * d₂ := mul_pos (mul_pos (by norm_num) hD₂₃_sq) hd₂
  have hC_coeff : 0 < 3 * D₂₃ ^ 2 * d₃ := mul_pos (mul_pos (by norm_num) hD₂₃_sq) hd₃
  have hD₁₂_ne : D₁₂ ≠ 0 := left_ne_zero_of_mul (ne_of_gt hsign)
  have hsum : A * X ^ 2 + B * Y ^ 2 + C * Z ^ 2 = 0 := by
    simp only [threeFlavorInfinityConic_apply] at hconic
    dsimp only [A, B, C, D₂₃, D₃₁, D₁₂]
    linear_combination hconic
  rcases lt_trichotomy D₁₂ 0 with hneg | hzero | hpos
  · have hD₃₁_neg : D₃₁ < 0 := neg_of_mul_pos_right hsign hneg.le
    have hA_neg : A < 0 := neg_of_mul_pos_left hA hneg.le
    have hB_neg : B < 0 := mul_neg_of_pos_of_neg hB_coeff hD₃₁_neg
    have hC_neg : C < 0 := mul_neg_of_pos_of_neg hC_coeff hneg
    have h1 : A * X ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hA_neg.le (sq_nonneg X)
    have h2 : B * Y ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hB_neg.le (sq_nonneg Y)
    have h3 : C * Z ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hC_neg.le (sq_nonneg Z)
    have hX2 : X ^ 2 = 0 := (mul_eq_zero.mp (by linarith)).resolve_left hA_neg.ne
    have hY2 : Y ^ 2 = 0 := (mul_eq_zero.mp (by linarith)).resolve_left hB_neg.ne
    have hZ2 : Z ^ 2 = 0 := (mul_eq_zero.mp (by linarith)).resolve_left hC_neg.ne
    exact ⟨sq_eq_zero_iff.mp hX2, sq_eq_zero_iff.mp hY2, sq_eq_zero_iff.mp hZ2⟩
  · exact absurd hzero hD₁₂_ne
  · have hD₃₁_pos : 0 < D₃₁ := pos_of_mul_pos_right hsign hpos.le
    have hA_pos : 0 < A := pos_of_mul_pos_left hA hpos.le
    have hB_pos : 0 < B := mul_pos hB_coeff hD₃₁_pos
    have hC_pos : 0 < C := mul_pos hC_coeff hpos
    have h1 : 0 ≤ A * X ^ 2 := mul_nonneg hA_pos.le (sq_nonneg X)
    have h2 : 0 ≤ B * Y ^ 2 := mul_nonneg hB_pos.le (sq_nonneg Y)
    have h3 : 0 ≤ C * Z ^ 2 := mul_nonneg hC_pos.le (sq_nonneg Z)
    have hX2 : X ^ 2 = 0 := (mul_eq_zero.mp (by linarith)).resolve_left hA_pos.ne'
    have hY2 : Y ^ 2 = 0 := (mul_eq_zero.mp (by linarith)).resolve_left hB_pos.ne'
    have hZ2 : Z ^ 2 = 0 := (mul_eq_zero.mp (by linarith)).resolve_left hC_pos.ne'
    exact ⟨sq_eq_zero_iff.mp hX2, sq_eq_zero_iff.mp hY2, sq_eq_zero_iff.mp hZ2⟩

/-! ### Mordell Ch. 7, Theorem 5 and finite-step decidability -/

/-- Mordell's search box (`\label{eq:pt}`, eqs. 299–303) for nontrivial
integer solutions to `a * X^2 + b * Y^2 + c * Z^2 = 0` with `b, c > 0`. -/
abbrev mordellConicBounded (a b c X Y Z : ℤ) : Prop :=
  Int.mordellConicBounded a b c X Y Z

theorem mordellConicBounded_iff (a b c X Y Z : ℤ) :
    mordellConicBounded a b c X Y Z ↔ X ^ 2 ≤ b * c ∧ Y ^ 2 ≤ |a| * c ∧ Z ^ 2 ≤ |a| * b :=
  Int.mordellConicBounded_iff a b c X Y Z

/-- Mordell (1969), Chapter 7, Theorem 5 (Holzer's theorem; `\label{eq:pt}`,
lines 297–303): if `a X^2 + b Y^2 + c Z^2 = 0` (`a : ℤ`, `b, c > 0`) has a nontrivial integer
solution, then it has a nontrivial integer solution `(X₀, Y₀, Z₀)` satisfying
`mordellConicBounded a b c X₀ Y₀ Z₀` (`X₀^2 ≤ b c ∧ Y₀^2 ≤ |a| c ∧ Z₀^2 ≤ |a| b`). -/
theorem mordell_conic_bounded {a b c : ℤ} (hb : 0 < b) (hc : 0 < c)
    (hsol : ∃ X Y Z : ℤ,
      (X ≠ 0 ∨ Y ≠ 0 ∨ Z ≠ 0) ∧ a * X ^ 2 + b * Y ^ 2 + c * Z ^ 2 = 0) :
    ∃ X₀ Y₀ Z₀ : ℤ, (X₀ ≠ 0 ∨ Y₀ ≠ 0 ∨ Z₀ ≠ 0) ∧
      a * X₀ ^ 2 + b * Y₀ ^ 2 + c * Z₀ ^ 2 = 0 ∧
      mordellConicBounded a b c X₀ Y₀ Z₀ :=
  Int.mordell_conic_bounded hb hc hsol

/-- Finite search equivalence for `\label{eq:pt}`–`\label{eq:int}` (lines 298–304): when
`b, c > 0`, `a X^2 + b Y^2 + c Z^2 = 0` has a nontrivial integer solution if and only if there
exists a nontrivial integer triple inside the finite box `|X₀| ≤ √(b c)`, `|Y₀| ≤ √(|a| c)`,
`|Z₀| ≤ √(|a| b)`. -/
theorem mordell_conic_bounded_iff_box {a b c : ℤ} (hb : 0 < b) (hc : 0 < c) :
    (∃ X Y Z : ℤ, (X ≠ 0 ∨ Y ≠ 0 ∨ Z ≠ 0) ∧ a * X ^ 2 + b * Y ^ 2 + c * Z ^ 2 = 0) ↔
      ∃ X₀ ∈ Finset.Icc (-(b * c).sqrt) (b * c).sqrt,
        ∃ Y₀ ∈ Finset.Icc (-(|a| * c).sqrt) (|a| * c).sqrt,
          ∃ Z₀ ∈ Finset.Icc (-(|a| * b).sqrt) (|a| * b).sqrt,
            (X₀ ≠ 0 ∨ Y₀ ≠ 0 ∨ Z₀ ≠ 0) ∧ a * X₀ ^ 2 + b * Y₀ ^ 2 + c * Z₀ ^ 2 = 0 :=
  Int.mordell_conic_bounded_iff_box hb hc

/-- Finite-box decision helper checking whether `a X^2 + b Y^2 + c Z^2 = 0` has a nontrivial
solution inside Mordell's search box `|X| ≤ √(bc)`, `|Y| ≤ √(|a|c)`, `|Z| ≤ √(|a|b)`. -/
abbrev hasNontrivialConicBox (a b c : ℤ) : Bool :=
  Int.hasNontrivialConicBox a b c

theorem hasNontrivialConicBox_apply (a b c : ℤ) :
    hasNontrivialConicBox a b c =
      decide (∃ X₀ ∈ Finset.Icc (-(b * c).sqrt) (b * c).sqrt,
        ∃ Y₀ ∈ Finset.Icc (-(|a| * c).sqrt) (|a| * c).sqrt,
          ∃ Z₀ ∈ Finset.Icc (-(|a| * b).sqrt) (|a| * b).sqrt,
            (X₀ ≠ 0 ∨ Y₀ ≠ 0 ∨ Z₀ ≠ 0) ∧ a * X₀ ^ 2 + b * Y₀ ^ 2 + c * Z₀ ^ 2 = 0) :=
  Int.hasNontrivialConicBox_apply a b c

/-- Finite-step decision procedure for nontrivial integer solvability of any diagonal ternary
conic `a X^2 + b Y^2 + c Z^2 = 0` (`a, b, c : ℤ`). -/
abbrev hasNontrivialConicSol (a b c : ℤ) : Bool :=
  Int.hasNontrivialConicSol a b c

theorem hasNontrivialConicSol_apply (a b c : ℤ) :
    hasNontrivialConicSol a b c =
      if a = 0 ∨ b = 0 ∨ c = 0 then true
      else if 0 < b ∧ 0 < c then hasNontrivialConicBox a b c
      else if b < 0 ∧ c < 0 then hasNontrivialConicBox (-a) (-b) (-c)
      else if 0 < a ∧ 0 < c then hasNontrivialConicBox b a c
      else if a < 0 ∧ c < 0 then hasNontrivialConicBox (-b) (-a) (-c)
      else if 0 < a ∧ 0 < b then hasNontrivialConicBox c a b
      else hasNontrivialConicBox (-c) (-a) (-b) :=
  Int.hasNontrivialConicSol_apply a b c

/-- Soundness and completeness of the finite-step decision procedure `hasNontrivialConicSol` for
all `a, b, c : ℤ`. -/
theorem hasNontrivialConicSol_eq_true_iff (a b c : ℤ) :
    hasNontrivialConicSol a b c = true ↔
      ∃ X Y Z : ℤ, (X ≠ 0 ∨ Y ≠ 0 ∨ Z ≠ 0) ∧ a * X ^ 2 + b * Y ^ 2 + c * Z ^ 2 = 0 :=
  Int.hasNontrivialConicSol_eq_true_iff a b c

/-- Finite-step decision procedure (`\label{eq:W0}`, lines
291–304) for whether `threeFlavorInfinityConic d₁ T₁ d₂ T₂ d₃ T₃ X Y Z = 0` has a nontrivial
integer solution `(X, Y, Z) ≠ (0, 0, 0)`. -/
@[expose] def hasNontrivialInfinityPoint (d₁ T₁ d₂ T₂ d₃ T₃ : ℤ) : Bool :=
  let D₂₃ := d₂ * T₃ - d₃ * T₂
  let D₃₁ := d₃ * T₁ - d₁ * T₃
  let D₁₂ := d₁ * T₂ - d₂ * T₁
  hasNontrivialConicSol
    (d₁ * D₂₃ ^ 3 + d₂ * D₃₁ ^ 3 + d₃ * D₁₂ ^ 3)
    (3 * D₂₃ ^ 2 * d₂ * D₃₁)
    (3 * D₂₃ ^ 2 * d₃ * D₁₂)

@[simp, grind =]
theorem hasNontrivialInfinityPoint_apply (d₁ T₁ d₂ T₂ d₃ T₃ : ℤ) :
    hasNontrivialInfinityPoint d₁ T₁ d₂ T₂ d₃ T₃ =
      hasNontrivialConicSol
        (d₁ * (d₂ * T₃ - d₃ * T₂) ^ 3 + d₂ * (d₃ * T₁ - d₁ * T₃) ^ 3 +
          d₃ * (d₁ * T₂ - d₂ * T₁) ^ 3)
        (3 * (d₂ * T₃ - d₃ * T₂) ^ 2 * d₂ * (d₃ * T₁ - d₁ * T₃))
        (3 * (d₂ * T₃ - d₃ * T₂) ^ 2 * d₃ * (d₁ * T₂ - d₂ * T₁)) :=
  rfl

/-- Exact equivalence between the finite search `hasNontrivialInfinityPoint` and existence of a
nontrivial integer solution to `threeFlavorInfinityConic = 0` (Section 3.2.1, lines 291–304). -/
theorem hasNontrivialInfinityPoint_eq_true_iff (d₁ T₁ d₂ T₂ d₃ T₃ : ℤ) :
    hasNontrivialInfinityPoint d₁ T₁ d₂ T₂ d₃ T₃ = true ↔
      ∃ X Y Z : ℤ, (X ≠ 0 ∨ Y ≠ 0 ∨ Z ≠ 0) ∧
        threeFlavorInfinityConic d₁ T₁ d₂ T₂ d₃ T₃ X Y Z = 0 := by
  rw [hasNontrivialInfinityPoint_apply, hasNontrivialConicSol_eq_true_iff]
  refine exists_congr fun X ↦ exists_congr fun Y ↦ exists_congr fun Z ↦ and_congr_right fun _ ↦ ?_
  rw [threeFlavorInfinityConic_apply]
  constructor <;> intro h <;> linear_combination h

/-- Finite-box Mordell characterization of `threeFlavorInfinityConic = 0` (`\label{eq:W0}`,
lines 291–304) when `d₂, d₃ > 0`, `D₂₃ ≠ 0`, and
`D₁₂ * D₃₁ > 0`: nontrivial solutions exist if and only if one lies inside the explicit Mordell
box `X₀^2 ≤ |B C|`, `Y₀^2 ≤ |A C|`, `Z₀^2 ≤ |A B|`. -/
theorem threeFlavorInfinityConic_nontrivial_solvable_iff_bounded
    {d₁ T₁ d₂ T₂ d₃ T₃ : ℤ} (hd₂ : 0 < d₂) (hd₃ : 0 < d₃)
    (hD₂₃ : d₂ * T₃ - d₃ * T₂ ≠ 0)
    (hsign : 0 < (d₁ * T₂ - d₂ * T₁) * (d₃ * T₁ - d₁ * T₃)) :
    let D₂₃ := d₂ * T₃ - d₃ * T₂
    let D₃₁ := d₃ * T₁ - d₁ * T₃
    let D₁₂ := d₁ * T₂ - d₂ * T₁
    let A := d₁ * D₂₃ ^ 3 + d₂ * D₃₁ ^ 3 + d₃ * D₁₂ ^ 3
    let B := 3 * D₂₃ ^ 2 * d₂ * D₃₁
    let C := 3 * D₂₃ ^ 2 * d₃ * D₁₂
    (∃ X Y Z : ℤ, (X ≠ 0 ∨ Y ≠ 0 ∨ Z ≠ 0) ∧
      threeFlavorInfinityConic d₁ T₁ d₂ T₂ d₃ T₃ X Y Z = 0) ↔
      ∃ X₀ Y₀ Z₀ : ℤ, (X₀ ≠ 0 ∨ Y₀ ≠ 0 ∨ Z₀ ≠ 0) ∧
        threeFlavorInfinityConic d₁ T₁ d₂ T₂ d₃ T₃ X₀ Y₀ Z₀ = 0 ∧
        X₀ ^ 2 ≤ |B| * |C| ∧ Y₀ ^ 2 ≤ |A| * |C| ∧ Z₀ ^ 2 ≤ |A| * |B| := by
  intro D₂₃ D₃₁ D₁₂ A B C
  have hD₂₃_sq : 0 < D₂₃ ^ 2 := sq_pos_of_ne_zero hD₂₃
  have hB_coeff : 0 < 3 * D₂₃ ^ 2 * d₂ := mul_pos (mul_pos (by norm_num) hD₂₃_sq) hd₂
  have hC_coeff : 0 < 3 * D₂₃ ^ 2 * d₃ := mul_pos (mul_pos (by norm_num) hD₂₃_sq) hd₃
  have hD₁₂_ne : D₁₂ ≠ 0 := left_ne_zero_of_mul (ne_of_gt hsign)
  have hconic_eq : ∀ X Y Z : ℤ,
      threeFlavorInfinityConic d₁ T₁ d₂ T₂ d₃ T₃ X Y Z = A * X ^ 2 + B * Y ^ 2 + C * Z ^ 2 := by
    intro X Y Z
    rw [threeFlavorInfinityConic_apply]
    dsimp only [A, B, C, D₂₃, D₃₁, D₁₂]
    ring
  refine ⟨fun h ↦ ?_, fun ⟨X₀, Y₀, Z₀, hne, h0, _⟩ ↦ ⟨X₀, Y₀, Z₀, hne, h0⟩⟩
  simp_rw [hconic_eq] at h ⊢
  rcases lt_trichotomy D₁₂ 0 with hD₁₂_neg | hzero | hD₁₂_pos
  · have hD₃₁_neg : D₃₁ < 0 := neg_of_mul_pos_right hsign hD₁₂_neg.le
    have hB_neg : B < 0 := mul_neg_of_pos_of_neg hB_coeff hD₃₁_neg
    have hC_neg : C < 0 := mul_neg_of_pos_of_neg hC_coeff hD₁₂_neg
    have h' : ∃ X Y Z : ℤ,
        (X ≠ 0 ∨ Y ≠ 0 ∨ Z ≠ 0) ∧ (-A) * X ^ 2 + (-B) * Y ^ 2 + (-C) * Z ^ 2 = 0 := by
      rcases h with ⟨X, Y, Z, hne, h0⟩
      exact ⟨X, Y, Z, hne, by linarith⟩
    obtain ⟨X₀, Y₀, Z₀, hne, h0, hbd⟩ :=
      mordell_conic_bounded (neg_pos.mpr hB_neg) (neg_pos.mpr hC_neg) h'
    rw [mordellConicBounded_iff, abs_neg] at hbd
    rw [abs_of_neg hB_neg, abs_of_neg hC_neg]
    exact ⟨X₀, Y₀, Z₀, hne, by linarith, hbd⟩
  · exact absurd hzero hD₁₂_ne
  · have hD₃₁_pos : 0 < D₃₁ := pos_of_mul_pos_right hsign hD₁₂_pos.le
    have hB_pos : 0 < B := mul_pos hB_coeff hD₃₁_pos
    have hC_pos : 0 < C := mul_pos hC_coeff hD₁₂_pos
    obtain ⟨X₀, Y₀, Z₀, hne, h0, hbd⟩ := mordell_conic_bounded hB_pos hC_pos h
    rw [mordellConicBounded_iff] at hbd
    rw [abs_of_pos hB_pos, abs_of_pos hC_pos]
    exact ⟨X₀, Y₀, Z₀, hne, h0, hbd⟩

/-! ### Appendix A, Case 1: `SU(3)` with `r₁ = 3`, `r₂ = 6`, `r₃ = 1` -/

/-- Representation dimensions `(3, 6, 1)` for `SU(3)` with `r₁ = 3`, `r₂ = Sym²(3) = 6`,
`r₃ = 1` (`\label{app:A}`, eq. 777). -/
theorem su3_case1_dims :
    ![(repDim (suFundRep 3) : ℤ), (repDim (suSymRep 3) : ℤ),
      (repDim (suTrivialRep 3) : ℤ)] = ![3, 6, 1] := by
  simp only [repDim_suFundRep, repDim_suSymRep, repDim_suTrivialRep]
  decide

/-- Normalized Dynkin indices `(1, 5, 0)` for `SU(3)` with `r₁ = 3`, `r₂ = 6`, `r₃ = 1`. -/
theorem su3_case1_dynkinIndices :
    HasDynkinIndex (suFundRep 3) (suFundTraceForm 3) 1 ∧
    HasDynkinIndex (suSymRep 3) (suFundTraceForm 3) 5 ∧
    HasDynkinIndex (suTrivialRep 3) (suFundTraceForm 3) 0 :=
  ⟨hasDynkinIndex_suFundRep 3, hasDynkinIndex_suSymRep 3, hasDynkinIndex_suTrivialRep 3⟩

/-- Specialization of `threeFlavorInfinityConic` to `SU(3)` `(3, 6, 1)` gives
`45 * (8 * X^2 + 10 * Y^2 + 15 * Z^2)` (`\label{app:A}`, eq. 780). -/
theorem threeFlavorInfinityConic_su3_case1 (X Y Z : ℤ) :
    threeFlavorInfinityConic 3 1 6 5 1 0 X Y Z =
      45 * (8 * X ^ 2 + 10 * Y ^ 2 + 15 * Z ^ 2) := by
  simp only [threeFlavorInfinityConic_apply]
  ring

/-- Appendix A Case 1 (eqs. 780–782): `8 * X^2 + 10 * Y^2 + 15 * Z^2 = 0` has only the trivial
integer solution `(0, 0, 0)`. -/
theorem su3_case1_no_nontrivial_solution {X Y Z : ℤ}
    (h : 8 * X ^ 2 + 10 * Y ^ 2 + 15 * Z ^ 2 = 0) :
    X = 0 ∧ Y = 0 ∧ Z = 0 := by
  have hX2 : X ^ 2 = 0 := by nlinarith [sq_nonneg X, sq_nonneg Y, sq_nonneg Z]
  have hY2 : Y ^ 2 = 0 := by nlinarith [sq_nonneg X, sq_nonneg Y, sq_nonneg Z]
  have hZ2 : Z ^ 2 = 0 := by nlinarith [sq_nonneg X, sq_nonneg Y, sq_nonneg Z]
  exact ⟨sq_eq_zero_iff.mp hX2, sq_eq_zero_iff.mp hY2, sq_eq_zero_iff.mp hZ2⟩

/-- Corollary for `SU(3)` `(3, 6, 1)`: every anomaly-cancelled charge assignment with `p₁ = q₁`
(`W = 0`) is purely vectorlike (`p₁ = q₁ = 0`, `p₂ + q₂ = 0`, `p₃ + q₃ = 0`). -/
theorem su3_case1_W0_no_chiral_solution {p₁ p₂ p₃ q₁ q₂ q₃ : ℤ} (hW : p₁ = q₁)
    (h : IsAnomalyCancelled ![3, 6, 1] ![1, 5, 0] ![p₁, p₂, p₃] ![q₁, q₂, q₃]) :
    p₁ = 0 ∧ q₁ = 0 ∧ p₂ + q₂ = 0 ∧ p₃ + q₃ = 0 := by
  have hX0 : p₁ + q₁ = 0 := by
    by_contra hne
    have hconic := ((threeFlavor_W0_iff_anomalyCancelled (d₁ := 3) (T₁ := 1) (d₂ := 6) (T₂ := 5)
      (d₃ := 1) (T₃ := 0) (p₁ := p₁) (p₂ := p₂) (p₃ := p₃) (q₁ := q₁) (q₂ := q₂) (q₃ := q₃)
      (by norm_num) hW hne).mp h).2.2
    rw [threeFlavorInfinityConic_su3_case1] at hconic
    have hq : 8 * (p₁ + q₁) ^ 2 + 10 * (p₂ - q₂) ^ 2 + 15 * (p₃ - q₃) ^ 2 = 0 := by omega
    exact hne (su3_case1_no_nontrivial_solution hq).1
  rw [isAnomalyCancelled_def] at h
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Matrix.cons_val_succ] at h
  refine ⟨by linarith, by linarith, by omega, by omega⟩

/-! ### Appendix A, Case 2: `SU(4)` with `r₁ = 4`, `r₂ = 1`, `r₃ = 6` -/

/-- Representation dimensions `(4, 1, 6)` for `SU(4)` with `r₁ = 4`, `r₂ = 1`,
`r₃ = Λ²(4) = 6` (`\label{app:A}`, eq. 786). -/
theorem su4_case2_dims :
    ![(repDim (suFundRep 4) : ℤ), (repDim (suTrivialRep 4) : ℤ),
      (repDim (suAntisymRep 4) : ℤ)] = ![4, 1, 6] := by
  simp only [repDim_suFundRep, repDim_suTrivialRep, repDim_suAntisymRep]
  decide

/-- Normalized Dynkin indices `(1, 0, 2)` for `SU(4)` with `r₁ = 4`, `r₂ = 1`, `r₃ = 6`. -/
theorem su4_case2_dynkinIndices :
    HasDynkinIndex (suFundRep 4) (suFundTraceForm 4) 1 ∧
    HasDynkinIndex (suTrivialRep 4) (suFundTraceForm 4) 0 ∧
    HasDynkinIndex (suAntisymRep 4) (suFundTraceForm 4) 2 :=
  ⟨hasDynkinIndex_suFundRep 4, hasDynkinIndex_suTrivialRep 4,
    hasDynkinIndex_suAntisymRep 4 (by norm_num)⟩

/-- Specialization of `threeFlavorInfinityConic` to `SU(4)` `(4, 1, 6)` gives
`6 * (3 * X^2 - 4 * Y^2 - 12 * Z^2)` (`\label{app:A}`, eq. 789). -/
theorem threeFlavorInfinityConic_su4_case2 (X Y Z : ℤ) :
    threeFlavorInfinityConic 4 1 1 0 6 2 X Y Z =
      6 * (3 * X ^ 2 - 4 * Y ^ 2 - 12 * Z ^ 2) := by
  simp only [threeFlavorInfinityConic_apply]
  ring

/-- Particular base solution `(X₀, Y₀, Z₀) = (2, 0, 1)` to `3 * X^2 - 4 * Y^2 - 12 * Z^2 = 0`
(line 791). -/
theorem su4_case2_particular_solution :
    3 * (2 : ℤ) ^ 2 - 4 * (0 : ℤ) ^ 2 - 12 * (1 : ℤ) ^ 2 = 0 := by
  norm_num

/-- Unnormalized `X`-coordinate `8 k^2 + 6 ℓ^2` in Appendix A Case 2 (eq. 793). -/
@[expose] def su4Case2RawX (k ℓ : ℤ) : ℤ := 8 * k ^ 2 + 6 * ℓ ^ 2

/-- Unnormalized `Y`-coordinate `12 k ℓ` in Appendix A Case 2 (eq. 793). -/
@[expose] def su4Case2RawY (k ℓ : ℤ) : ℤ := 12 * k * ℓ

/-- Unnormalized `Z`-coordinate `4 k^2 - 3 ℓ^2` in Appendix A Case 2 (eq. 793). -/
@[expose] def su4Case2RawZ (k ℓ : ℤ) : ℤ := 4 * k ^ 2 - 3 * ℓ ^ 2

/-- Greatest common divisor `μ = gcd(8 k^2 + 6 ℓ^2, 12 k ℓ, 4 k^2 - 3 ℓ^2)` (eq. 797). -/
@[expose] def su4Case2Mu (k ℓ : ℤ) : ℤ :=
  Int.gcd (su4Case2RawX k ℓ) (Int.gcd (su4Case2RawY k ℓ) (su4Case2RawZ k ℓ))

/-- Normalized integer `X`-solution `(n / μ) * (8 k^2 + 6 ℓ^2)` (eq. 793). -/
@[expose] def su4Case2SolX (n k ℓ : ℤ) : ℤ := (n * su4Case2RawX k ℓ) / su4Case2Mu k ℓ

/-- Normalized integer `Y`-solution `(n / μ) * 12 k ℓ` (eq. 793). -/
@[expose] def su4Case2SolY (n k ℓ : ℤ) : ℤ := (n * su4Case2RawY k ℓ) / su4Case2Mu k ℓ

/-- Normalized integer `Z`-solution `(n / μ) * (4 k^2 - 3 ℓ^2)` (eq. 793). -/
@[expose] def su4Case2SolZ (n k ℓ : ℤ) : ℤ := (n * su4Case2RawZ k ℓ) / su4Case2Mu k ℓ

@[simp, grind =]
theorem su4Case2RawX_apply (k ℓ : ℤ) : su4Case2RawX k ℓ = 8 * k ^ 2 + 6 * ℓ ^ 2 := rfl

@[simp, grind =]
theorem su4Case2RawY_apply (k ℓ : ℤ) : su4Case2RawY k ℓ = 12 * k * ℓ := rfl

@[simp, grind =]
theorem su4Case2RawZ_apply (k ℓ : ℤ) : su4Case2RawZ k ℓ = 4 * k ^ 2 - 3 * ℓ ^ 2 := rfl

@[simp, grind =]
theorem su4Case2Mu_apply (k ℓ : ℤ) :
    su4Case2Mu k ℓ =
      Int.gcd (su4Case2RawX k ℓ) (Int.gcd (su4Case2RawY k ℓ) (su4Case2RawZ k ℓ)) :=
  rfl

@[simp, grind =]
theorem su4Case2SolX_apply (n k ℓ : ℤ) :
    su4Case2SolX n k ℓ = (n * su4Case2RawX k ℓ) / su4Case2Mu k ℓ := rfl

@[simp, grind =]
theorem su4Case2SolY_apply (n k ℓ : ℤ) :
    su4Case2SolY n k ℓ = (n * su4Case2RawY k ℓ) / su4Case2Mu k ℓ := rfl

@[simp, grind =]
theorem su4Case2SolZ_apply (n k ℓ : ℤ) :
    su4Case2SolZ n k ℓ = (n * su4Case2RawZ k ℓ) / su4Case2Mu k ℓ := rfl

private lemma su4Case2_raw_conic (k ℓ : ℤ) :
    3 * (su4Case2RawX k ℓ) ^ 2 - 4 * (su4Case2RawY k ℓ) ^ 2 -
      12 * (su4Case2RawZ k ℓ) ^ 2 = 0 := by
  simp only [su4Case2RawX_apply, su4Case2RawY_apply, su4Case2RawZ_apply]
  ring

private lemma su4Case2Mu_dvd_raw (k ℓ : ℤ) :
    su4Case2Mu k ℓ ∣ su4Case2RawX k ℓ ∧
    su4Case2Mu k ℓ ∣ su4Case2RawY k ℓ ∧
    su4Case2Mu k ℓ ∣ su4Case2RawZ k ℓ := by
  simp only [su4Case2Mu_apply]
  refine ⟨Int.gcd_dvd_left _ _, ?_, ?_⟩
  · exact dvd_trans (Int.gcd_dvd_right _ _) (Int.gcd_dvd_left _ _)
  · exact dvd_trans (Int.gcd_dvd_right _ _) (Int.gcd_dvd_right _ _)

/-- Soundness of the Appendix A Case 2 parametrization (eqs. 793–797): for all `n, k, ℓ ∈ ℤ`,
`(su4Case2SolX n k ℓ, su4Case2SolY n k ℓ, su4Case2SolZ n k ℓ)` solves
`3 X^2 - 4 Y^2 - 12 Z^2 = 0`. -/
theorem su4Case2_sound (n k ℓ : ℤ) :
    3 * (su4Case2SolX n k ℓ) ^ 2 - 4 * (su4Case2SolY n k ℓ) ^ 2 -
      12 * (su4Case2SolZ n k ℓ) ^ 2 = 0 := by
  obtain ⟨hx, hy, hz⟩ := su4Case2Mu_dvd_raw k ℓ
  obtain ⟨qx, hqx⟩ := hx
  obtain ⟨qy, hqy⟩ := hy
  obtain ⟨qz, hqz⟩ := hz
  set μ := su4Case2Mu k ℓ
  rcases eq_or_ne μ 0 with hμ0 | hμne
  · have hsx : su4Case2SolX n k ℓ = 0 := by
      rw [su4Case2SolX_apply]
      change (n * su4Case2RawX k ℓ) / μ = 0
      rw [hμ0, Int.ediv_zero]
    have hsy : su4Case2SolY n k ℓ = 0 := by
      rw [su4Case2SolY_apply]
      change (n * su4Case2RawY k ℓ) / μ = 0
      rw [hμ0, Int.ediv_zero]
    have hsz : su4Case2SolZ n k ℓ = 0 := by
      rw [su4Case2SolZ_apply]
      change (n * su4Case2RawZ k ℓ) / μ = 0
      rw [hμ0, Int.ediv_zero]
    rw [hsx, hsy, hsz]
    norm_num
  · have hsx : su4Case2SolX n k ℓ = n * qx := by
      simp only [su4Case2SolX_apply, μ, hqx]
      have : n * (μ * qx) = μ * (n * qx) := by ring
      rw [this, Int.mul_ediv_cancel_left _ hμne]
    have hsy : su4Case2SolY n k ℓ = n * qy := by
      simp only [su4Case2SolY_apply, μ, hqy]
      have : n * (μ * qy) = μ * (n * qy) := by ring
      rw [this, Int.mul_ediv_cancel_left _ hμne]
    have hsz : su4Case2SolZ n k ℓ = n * qz := by
      simp only [su4Case2SolZ_apply, μ, hqz]
      have : n * (μ * qz) = μ * (n * qz) := by ring
      rw [this, Int.mul_ediv_cancel_left _ hμne]
    have hraw := su4Case2_raw_conic k ℓ
    rw [hqx, hqy, hqz] at hraw
    have hq_conic : 3 * qx ^ 2 - 4 * qy ^ 2 - 12 * qz ^ 2 = 0 := by
      have : μ ^ 2 * (3 * qx ^ 2 - 4 * qy ^ 2 - 12 * qz ^ 2) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hμne)
    rw [hsx, hsy, hsz]
    calc
      3 * (n * qx) ^ 2 - 4 * (n * qy) ^ 2 - 12 * (n * qz) ^ 2
        = n ^ 2 * (3 * qx ^ 2 - 4 * qy ^ 2 - 12 * qz ^ 2) := by ring
      _ = 0 := by rw [hq_conic, mul_zero]

/-- Completeness of the Appendix A Case 2 parametrization (eqs. 793–797): every integer solution
`(X, Y, Z)` of `3 X^2 - 4 Y^2 - 12 Z^2 = 0` arises from `(n, k, ℓ) ∈ ℤ^3`. -/
theorem su4Case2_complete {X Y Z : ℤ} (h : 3 * X ^ 2 - 4 * Y ^ 2 - 12 * Z ^ 2 = 0) :
    ∃ n k ℓ : ℤ,
      X = su4Case2SolX n k ℓ ∧ Y = su4Case2SolY n k ℓ ∧ Z = su4Case2SolZ n k ℓ := by
  by_cases hXZ : X + 2 * Z = 0
  · have hX_eq : X = -2 * Z := by linarith
    have h4Y2 : 4 * Y ^ 2 = 0 := by
      have hsq : X ^ 2 = 4 * Z ^ 2 := by rw [hX_eq]; ring
      linarith
    have hY0 : Y = 0 := sq_eq_zero_iff.mp (by linarith)
    have hμ01 : su4Case2Mu 0 1 = 3 := by decide
    refine ⟨-Z, 0, 1, ?_, ?_, ?_⟩
    · simp only [su4Case2SolX_apply, su4Case2RawX_apply, hμ01, hX_eq]
      omega
    · simp only [su4Case2SolY_apply, su4Case2RawY_apply, hY0]
      simp
    · simp only [su4Case2SolZ_apply, su4Case2RawZ_apply, hμ01]
      omega
  · set k : ℤ := 3 * (X + 2 * Z)
    set ℓ : ℤ := 4 * Y
    set m : ℤ := 144 * (X + 2 * Z)
    have hm_ne : m ≠ 0 := mul_ne_zero (by norm_num) hXZ
    have hrawX : su4Case2RawX k ℓ = m * X := by
      simp only [su4Case2RawX_apply, k, ℓ, m]
      linear_combination -24 * h
    have hrawY : su4Case2RawY k ℓ = m * Y := by
      simp only [su4Case2RawY_apply, k, ℓ, m]
      ring
    have hrawZ : su4Case2RawZ k ℓ = m * Z := by
      simp only [su4Case2RawZ_apply, k, ℓ, m]
      linear_combination 12 * h
    have hμ_nat : Int.gcd (su4Case2RawX k ℓ) (Int.gcd (su4Case2RawY k ℓ) (su4Case2RawZ k ℓ)) =
        m.natAbs * Int.gcd X (Int.gcd Y Z) := by
      rw [hrawX, hrawY, hrawZ]
      generalize m = m₀
      change (m₀ * X).natAbs.gcd ((m₀ * Y).natAbs.gcd (m₀ * Z).natAbs) =
        m₀.natAbs * X.natAbs.gcd (Y.natAbs.gcd Z.natAbs)
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, Nat.gcd_mul_left, Nat.gcd_mul_left]
    have hμ_eq : su4Case2Mu k ℓ =
        (m.natAbs : ℤ) * (Int.gcd X (Int.gcd Y Z) : ℤ) := by
      simp only [su4Case2Mu_apply, hμ_nat, Nat.cast_mul]
    have hg_ne : (Int.gcd X (Int.gcd Y Z) : ℤ) ≠ 0 := by
      intro hg0
      have hg0' : X.natAbs.gcd (Y.natAbs.gcd Z.natAbs) = 0 := Int.ofNat_eq_zero.mp hg0
      have hX0 : X = 0 := Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp hg0').1
      have hZ0 : Z = 0 :=
        Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp (Nat.gcd_eq_zero_iff.mp hg0').2).2
      exact hXZ (by linarith)
    have hμ_ne : su4Case2Mu k ℓ ≠ 0 := by
      rw [hμ_eq]
      exact mul_ne_zero (Int.ofNat_ne_zero.mpr (Int.natAbs_ne_zero.mpr hm_ne)) hg_ne
    let g : ℤ := Int.gcd X (Int.gcd Y Z)
    let n : ℤ := if 0 ≤ m then g else -g
    have hnm : n * m = su4Case2Mu k ℓ := by
      rw [hμ_eq]
      dsimp only [n, g]
      split_ifs with hm_pos
      · rw [Int.natAbs_of_nonneg hm_pos]
        ring
      · rw [Int.ofNat_natAbs_of_nonpos (le_of_not_ge hm_pos)]
        ring
    refine ⟨n, k, ℓ, ?_, ?_, ?_⟩
    · simp only [su4Case2SolX_apply, hrawX]
      have : n * (m * X) = su4Case2Mu k ℓ * X := by linear_combination X * hnm
      rw [this, Int.mul_ediv_cancel_left _ hμ_ne]
    · simp only [su4Case2SolY_apply, hrawY]
      have : n * (m * Y) = su4Case2Mu k ℓ * Y := by linear_combination Y * hnm
      rw [this, Int.mul_ediv_cancel_left _ hμ_ne]
    · simp only [su4Case2SolZ_apply, hrawZ]
      have : n * (m * Z) = su4Case2Mu k ℓ * Z := by linear_combination Z * hnm
      rw [this, Int.mul_ediv_cancel_left _ hμ_ne]

/-- Exact equivalence (`\label{app:A}`, eqs. 789–797) characterizing all integer solutions
`(X, Y, Z)` of `3 * X^2 - 4 * Y^2 - 12 * Z^2 = 0` via the `(n, k, ℓ)` parametrization. -/
theorem su4Case2_iff (X Y Z : ℤ) :
    3 * X ^ 2 - 4 * Y ^ 2 - 12 * Z ^ 2 = 0 ↔
      ∃ n k ℓ : ℤ,
        X = su4Case2SolX n k ℓ ∧ Y = su4Case2SolY n k ℓ ∧ Z = su4Case2SolZ n k ℓ :=
  ⟨su4Case2_complete, fun ⟨n, k, ℓ, hX, hY, hZ⟩ ↦ by
    rw [hX, hY, hZ]
    exact su4Case2_sound n k ℓ⟩

/-- Unnormalized left-handed `U(1)` charges `p` (`W = 0`) for `SU(4)` `(4, 1, 6)`. -/
@[expose] def su4Case2RawP (k ℓ : ℤ) : Fin 3 → ℤ :=
  ![4 * k ^ 2 + 3 * ℓ ^ 2, -4 * k ^ 2 + 6 * k * ℓ - 3 * ℓ ^ 2, -3 * ℓ ^ 2]

/-- Unnormalized right-handed `U(1)` charges `q` (`W = 0`) for `SU(4)` `(4, 1, 6)`. -/
@[expose] def su4Case2RawQ (k ℓ : ℤ) : Fin 3 → ℤ :=
  ![4 * k ^ 2 + 3 * ℓ ^ 2, -4 * k ^ 2 - 6 * k * ℓ - 3 * ℓ ^ 2, -4 * k ^ 2]

/-- Normalization constant `gcd(p₁, p₂, p₃, q₁, q₂, q₃)` for `su4Case2RawP` and `su4Case2RawQ`. -/
@[expose] def su4Case2ChargeMu (k ℓ : ℤ) : ℤ :=
  Int.gcd (su4Case2RawP k ℓ 0) (Int.gcd (su4Case2RawP k ℓ 1)
    (Int.gcd (su4Case2RawP k ℓ 2) (Int.gcd (su4Case2RawQ k ℓ 0)
      (Int.gcd (su4Case2RawQ k ℓ 1) (su4Case2RawQ k ℓ 2)))))

/-- Normalized integer left-handed charges `p` (`W = 0`) for `SU(4)` `(4, 1, 6)`. -/
@[expose] def su4Case2P (k ℓ n : ℤ) : Fin 3 → ℤ :=
  fun i ↦ (n * su4Case2RawP k ℓ i) / su4Case2ChargeMu k ℓ

/-- Normalized integer right-handed charges `q` (`W = 0`) for `SU(4)` `(4, 1, 6)`. -/
@[expose] def su4Case2Q (k ℓ n : ℤ) : Fin 3 → ℤ :=
  fun i ↦ (n * su4Case2RawQ k ℓ i) / su4Case2ChargeMu k ℓ

@[simp, grind =]
theorem su4Case2RawP_apply (k ℓ : ℤ) :
    su4Case2RawP k ℓ =
      ![4 * k ^ 2 + 3 * ℓ ^ 2, -4 * k ^ 2 + 6 * k * ℓ - 3 * ℓ ^ 2, -3 * ℓ ^ 2] :=
  rfl

@[simp, grind =]
theorem su4Case2RawQ_apply (k ℓ : ℤ) :
    su4Case2RawQ k ℓ =
      ![4 * k ^ 2 + 3 * ℓ ^ 2, -4 * k ^ 2 - 6 * k * ℓ - 3 * ℓ ^ 2, -4 * k ^ 2] :=
  rfl

@[simp, grind =]
theorem su4Case2ChargeMu_apply (k ℓ : ℤ) :
    su4Case2ChargeMu k ℓ =
      Int.gcd (su4Case2RawP k ℓ 0) (Int.gcd (su4Case2RawP k ℓ 1)
        (Int.gcd (su4Case2RawP k ℓ 2) (Int.gcd (su4Case2RawQ k ℓ 0)
          (Int.gcd (su4Case2RawQ k ℓ 1) (su4Case2RawQ k ℓ 2))))) :=
  rfl

@[simp, grind =]
theorem su4Case2P_apply (k ℓ n : ℤ) (i : Fin 3) :
    su4Case2P k ℓ n i = (n * su4Case2RawP k ℓ i) / su4Case2ChargeMu k ℓ :=
  rfl

@[simp, grind =]
theorem su4Case2Q_apply (k ℓ n : ℤ) (i : Fin 3) :
    su4Case2Q k ℓ n i = (n * su4Case2RawQ k ℓ i) / su4Case2ChargeMu k ℓ :=
  rfl

private lemma su4Case2ChargeMu_dvd (k ℓ : ℤ) :
    (∀ i : Fin 3, su4Case2ChargeMu k ℓ ∣ su4Case2RawP k ℓ i) ∧
    (∀ i : Fin 3, su4Case2ChargeMu k ℓ ∣ su4Case2RawQ k ℓ i) := by
  simp only [su4Case2ChargeMu_apply]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i
  · exact Int.gcd_dvd_left _ _
  · exact dvd_trans (Int.gcd_dvd_right _ _) (Int.gcd_dvd_left _ _)
  · exact dvd_trans (Int.gcd_dvd_right _ _)
      (dvd_trans (Int.gcd_dvd_right _ _) (Int.gcd_dvd_left _ _))
  · exact dvd_trans (Int.gcd_dvd_right _ _) (dvd_trans (Int.gcd_dvd_right _ _)
      (dvd_trans (Int.gcd_dvd_right _ _) (Int.gcd_dvd_left _ _)))
  · exact dvd_trans (Int.gcd_dvd_right _ _) (dvd_trans (Int.gcd_dvd_right _ _)
      (dvd_trans (Int.gcd_dvd_right _ _)
        (dvd_trans (Int.gcd_dvd_right _ _) (Int.gcd_dvd_left _ _))))
  · exact dvd_trans (Int.gcd_dvd_right _ _) (dvd_trans (Int.gcd_dvd_right _ _)
      (dvd_trans (Int.gcd_dvd_right _ _)
        (dvd_trans (Int.gcd_dvd_right _ _) (Int.gcd_dvd_right _ _))))

/-- Soundness of `(su4Case2P k ℓ n, su4Case2Q k ℓ n)` for `SU(4)` `(4, 1, 6)` anomaly
cancellation for all `k, ℓ, n : ℤ`. -/
theorem isAnomalyCancelled_su4Case2 (k ℓ n : ℤ) :
    IsAnomalyCancelled ![4, 1, 6] ![1, 0, 2] (su4Case2P k ℓ n) (su4Case2Q k ℓ n) := by
  have hraw : IsAnomalyCancelled ![4, 1, 6] ![1, 0, 2]
      (su4Case2RawP k ℓ) (su4Case2RawQ k ℓ) := by
    rw [isAnomalyCancelled_def]
    simp only [Fin.sum_univ_three, su4Case2RawP_apply, su4Case2RawQ_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ]
    refine ⟨by ring, by ring, by ring⟩
  obtain ⟨hdvdP, hdvdQ⟩ := su4Case2ChargeMu_dvd k ℓ
  set μ := su4Case2ChargeMu k ℓ
  rcases eq_or_ne μ 0 with hμ0 | hμne
  · rw [isAnomalyCancelled_def]
    simp only [Fin.sum_univ_three, su4Case2P_apply, su4Case2Q_apply]
    simp only [show su4Case2ChargeMu k ℓ = 0 from hμ0, Int.ediv_zero]
    norm_num
  · have hmulP : ∀ i : Fin 3, μ * su4Case2P k ℓ n i = n * su4Case2RawP k ℓ i := fun i ↦ by
      rw [su4Case2P_apply]
      exact Int.mul_ediv_cancel' (dvd_mul_of_dvd_right (hdvdP i) n)
    have hmulQ : ∀ i : Fin 3, μ * su4Case2Q k ℓ n i = n * su4Case2RawQ k ℓ i := fun i ↦ by
      rw [su4Case2Q_apply]
      exact Int.mul_ediv_cancel' (dvd_mul_of_dvd_right (hdvdQ i) n)
    rw [isAnomalyCancelled_def] at hraw ⊢
    rcases hraw with ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · apply mul_left_cancel₀ hμne
      rw [mul_zero, Finset.mul_sum]
      calc
        ∑ i : Fin 3, μ * ((su4Case2P k ℓ n i + su4Case2Q k ℓ n i) * ![1, 0, 2] i)
          = ∑ i : Fin 3, n * ((su4Case2RawP k ℓ i + su4Case2RawQ k ℓ i) * ![1, 0, 2] i) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              have hp := hmulP i
              have hq := hmulQ i
              linear_combination ![1, 0, 2] i * (hp + hq)
        _ = n * ∑ i : Fin 3, (su4Case2RawP k ℓ i + su4Case2RawQ k ℓ i) * ![1, 0, 2] i := by
              rw [← Finset.mul_sum]
        _ = 0 := by rw [h1, mul_zero]
    · apply mul_left_cancel₀ hμne
      rw [mul_zero, Finset.mul_sum]
      calc
        ∑ i : Fin 3, μ * ((su4Case2P k ℓ n i + su4Case2Q k ℓ n i) * ![4, 1, 6] i)
          = ∑ i : Fin 3, n * ((su4Case2RawP k ℓ i + su4Case2RawQ k ℓ i) * ![4, 1, 6] i) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              have hp := hmulP i
              have hq := hmulQ i
              linear_combination ![4, 1, 6] i * (hp + hq)
        _ = n * ∑ i : Fin 3, (su4Case2RawP k ℓ i + su4Case2RawQ k ℓ i) * ![4, 1, 6] i := by
              rw [← Finset.mul_sum]
        _ = 0 := by rw [h2, mul_zero]
    · apply mul_left_cancel₀ (pow_ne_zero 3 hμne)
      rw [mul_zero, Finset.mul_sum]
      calc
        ∑ i : Fin 3,
            μ ^ 3 * ((su4Case2P k ℓ n i ^ 3 + su4Case2Q k ℓ n i ^ 3) * ![4, 1, 6] i)
          = ∑ i : Fin 3, n ^ 3 *
              ((su4Case2RawP k ℓ i ^ 3 + su4Case2RawQ k ℓ i ^ 3) * ![4, 1, 6] i) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              have hp := hmulP i
              have hq := hmulQ i
              calc
                μ ^ 3 * ((su4Case2P k ℓ n i ^ 3 + su4Case2Q k ℓ n i ^ 3) * ![4, 1, 6] i)
                  = ((μ * su4Case2P k ℓ n i) ^ 3 + (μ * su4Case2Q k ℓ n i) ^ 3) *
                      ![4, 1, 6] i := by ring
                _ = ((n * su4Case2RawP k ℓ i) ^ 3 + (n * su4Case2RawQ k ℓ i) ^ 3) *
                      ![4, 1, 6] i := by rw [hp, hq]
                _ = n ^ 3 * ((su4Case2RawP k ℓ i ^ 3 + su4Case2RawQ k ℓ i ^ 3) *
                      ![4, 1, 6] i) := by ring
        _ = n ^ 3 * ∑ i : Fin 3,
              (su4Case2RawP k ℓ i ^ 3 + su4Case2RawQ k ℓ i ^ 3) * ![4, 1, 6] i := by
              rw [← Finset.mul_sum]
        _ = 0 := by rw [h3, mul_zero]

private lemma three_dvd_int_gcd {a b : ℤ} (ha : (3 : ℤ) ∣ a) (hb : (3 : ℤ) ∣ b) :
    (3 : ℤ) ∣ (Int.gcd a b : ℤ) :=
  Int.ofNat_dvd.mpr (Nat.dvd_gcd (Int.natCast_dvd.mp ha) (Int.natCast_dvd.mp hb))

private lemma su4Case2ChargeMu_k_one (k : ℕ) :
    su4Case2ChargeMu (k : ℤ) 1 = if (3 : ℤ) ∣ (k : ℤ) then 3 else 1 := by
  set μ := su4Case2ChargeMu (k : ℤ) 1
  have hμ_nonneg : 0 ≤ μ := by
    simp only [μ, su4Case2ChargeMu_apply]
    exact Int.natCast_nonneg _
  have hdvd3 : μ ∣ (3 : ℤ) := by
    have h := (su4Case2ChargeMu_dvd (k : ℤ) 1).1 2
    simp only [su4Case2RawP_apply, Fin.isValue, Matrix.cons_val_two, one_pow, mul_one] at h
    exact dvd_neg.mp h
  have hdvd3_nat : μ.natAbs ∣ 3 := by
    simpa using Int.natAbs_dvd_natAbs.mpr hdvd3
  have hp3 : Nat.Prime 3 := by decide
  have hcases : μ = 1 ∨ μ = 3 := by
    rcases (Nat.dvd_prime hp3).mp hdvd3_nat with h1 | h3
    · left; omega
    · right; omega
  by_cases hk : (3 : ℤ) ∣ (k : ℤ)
  · simp only [hk, ↓reduceIte]
    rcases hk with ⟨m, hm⟩
    have h3_dvd_μ : (3 : ℤ) ∣ μ := by
      simp only [μ, su4Case2ChargeMu_apply, su4Case2RawP_apply, su4Case2RawQ_apply, hm,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ]
      refine three_dvd_int_gcd ⟨12 * m ^ 2 + 1, by ring⟩
        (three_dvd_int_gcd ⟨-12 * m ^ 2 + 6 * m - 1, by ring⟩
          (three_dvd_int_gcd ⟨-1, by ring⟩
            (three_dvd_int_gcd ⟨12 * m ^ 2 + 1, by ring⟩
              (three_dvd_int_gcd ⟨-12 * m ^ 2 - 6 * m - 1, by ring⟩
                ⟨-12 * m ^ 2, by ring⟩))))
    omega
  · simp only [hk, ↓reduceIte]
    rcases hcases with hμ1 | hμ3
    · exact hμ1
    · exfalso
      have h3q2 : (3 : ℤ) ∣ su4Case2RawQ (k : ℤ) 1 2 := by
        rw [← hμ3]
        exact (su4Case2ChargeMu_dvd (k : ℤ) 1).2 2
      simp only [su4Case2RawQ_apply, Fin.isValue, Matrix.cons_val_two] at h3q2
      have h3k2_nat : 3 ∣ 4 * k ^ 2 := by
        have : (3 : ℤ) ∣ (4 * k ^ 2 : ℕ) := by
          push_cast
          exact dvd_neg.mp h3q2
        exact Int.ofNat_dvd.mp this
      rcases hp3.dvd_mul.mp h3k2_nat with h34 | h3k2
      · omega
      · exact hk (Int.natCast_dvd_natCast.mpr (hp3.dvd_of_dvd_pow h3k2))

/-- Concrete chiral `W = 0` (`p₁ = q₁ = 2`) anomaly-free charge assignment for `SU(4)` `(4, 1, 6)`
corresponding to `(X, Y, Z) = (2, 0, 1)` (`n = 1, k = 1, ℓ = 0`). -/
theorem su4Case2_chiral_witness_base :
    IsAnomalyCancelled ![4, 1, 6] ![1, 0, 2] ![2, -2, 0] ![2, -2, -2] := by
  rw [isAnomalyCancelled_def]
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ]
  norm_num

/-- Concrete chiral `W = 0` (`p₁ = q₁ = 14`) anomaly-free charge assignment for `SU(4)`
`(4, 1, 6)` corresponding to `(X, Y, Z) = (14, 12, 1)` (`n = 1, k = 1, ℓ = 1`). -/
theorem su4Case2_chiral_witness_k1_l1 :
    IsAnomalyCancelled ![4, 1, 6] ![1, 0, 2] ![14, -2, -6] ![14, -26, -8] := by
  rw [isAnomalyCancelled_def]
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ]
  norm_num

/-- Appendix A Case 2 (`\label{app:A}`, line 784): setting `ℓ = 1, n = 1` in
`(su4Case2P, su4Case2Q)` produces an infinite injective family of primitive chiral
(`p₁ = q₁`, `0 < p₁ + q₁`) anomaly-free charge assignments for `SU(4)` `(4, 1, 6)` indexed by
`k : ℕ` (`1 ≤ k`). -/
theorem su4Case2_infinite_primitive_chiral_solutions :
    (∀ k : ℕ, 1 ≤ k →
      let p := su4Case2P (k : ℤ) 1 1
      let q := su4Case2Q (k : ℤ) 1 1
      IsAnomalyCancelled ![4, 1, 6] ![1, 0, 2] p q ∧
      (p 0 = q 0 ∧ 0 < p 0 + q 0) ∧
      Nat.Coprime (p 0).natAbs (Nat.gcd (p 1).natAbs (p 2).natAbs)) ∧
    (∀ k₁ k₂ : ℕ, 1 ≤ k₁ → 1 ≤ k₂ →
      (su4Case2P (k₁ : ℤ) 1 1, su4Case2Q (k₁ : ℤ) 1 1) =
        (su4Case2P (k₂ : ℤ) 1 1, su4Case2Q (k₂ : ℤ) 1 1) →
      k₁ = k₂) := by
  refine ⟨fun k hk ↦ ?_, fun k₁ k₂ hk₁ hk₂ heq ↦ ?_⟩
  · dsimp only
    refine ⟨isAnomalyCancelled_su4Case2 (k : ℤ) 1 1, ⟨?_, ?_⟩, ?_⟩
    · simp only [su4Case2P_apply, su4Case2Q_apply, su4Case2RawP_apply, su4Case2RawQ_apply,
        Fin.isValue, Matrix.cons_val_zero]
    · simp only [su4Case2P_apply, su4Case2Q_apply, su4Case2RawP_apply, su4Case2RawQ_apply,
        su4Case2ChargeMu_k_one, Fin.isValue, Matrix.cons_val_zero, one_mul, one_pow, mul_one]
      by_cases h3 : (3 : ℤ) ∣ (k : ℤ)
      · simp only [h3, ↓reduceIte]
        rcases h3 with ⟨m, hm⟩
        have hm1 : 1 ≤ m := by omega
        have hdiv : (4 * (k : ℤ) ^ 2 + 3) / 3 = 12 * m ^ 2 + 1 := by
          rw [hm]
          have : 4 * (3 * m) ^ 2 + 3 = 3 * (12 * m ^ 2 + 1) := by ring
          rw [this, Int.mul_ediv_cancel_left _ (by norm_num)]
        rw [hdiv]
        nlinarith [hm1]
      · simp only [h3, ↓reduceIte, Int.ediv_one]
        nlinarith [show (1 : ℤ) ≤ (k : ℤ) from by exact_mod_cast hk]
    · simp only [su4Case2P_apply, su4Case2RawP_apply, su4Case2ChargeMu_k_one, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_two, one_mul, one_pow, mul_one]
      by_cases h3 : (3 : ℤ) ∣ (k : ℤ)
      · simp only [h3, ↓reduceIte]
        change Nat.Coprime ((4 * (k : ℤ) ^ 2 + 3) / 3).natAbs
          (Nat.gcd ((-4 * (k : ℤ) ^ 2 + 6 * (k : ℤ) - 3) / 3).natAbs ((-3 : ℤ) / 3).natAbs)
        have hp2 : ((-3 : ℤ) / 3).natAbs = 1 := by decide
        rw [hp2, Nat.gcd_one_right]
        exact Nat.coprime_one_right _
      · simp only [h3, ↓reduceIte, Int.ediv_one]
        have hp3 : Nat.Prime 3 := by decide
        have hnot3 : ¬ 3 ∣ (4 * (k : ℤ) ^ 2 + 3).natAbs := by
          intro hdvd
          have h3z : (3 : ℤ) ∣ 4 * (k : ℤ) ^ 2 + 3 := by
            exact Int.ofNat_dvd_left.mpr hdvd
          have h3k2 : (3 : ℤ) ∣ 4 * (k : ℤ) ^ 2 := by
            have : 4 * (k : ℤ) ^ 2 = (4 * (k : ℤ) ^ 2 + 3) - 3 := by ring
            rw [this]
            exact dvd_sub h3z (dvd_refl 3)
          have h3k2_nat : 3 ∣ 4 * k ^ 2 := by
            have : (3 : ℤ) ∣ (4 * k ^ 2 : ℕ) := by push_cast; exact h3k2
            exact Int.ofNat_dvd.mp this
          rcases hp3.dvd_mul.mp h3k2_nat with h34 | h3k2'
          · omega
          · exact h3 (Int.natCast_dvd_natCast.mpr (hp3.dvd_of_dvd_pow h3k2'))
        have hcop3 : Nat.Coprime (4 * (k : ℤ) ^ 2 + 3).natAbs 3 :=
          (hp3.coprime_iff_not_dvd.mpr hnot3).symm
        exact hcop3.coprime_dvd_right (Nat.gcd_dvd_right _ _)
  · have hp0 : su4Case2P (k₁ : ℤ) 1 1 0 = su4Case2P (k₂ : ℤ) 1 1 0 :=
      congrFun (congrArg Prod.fst heq) 0
    have hp2 : su4Case2P (k₁ : ℤ) 1 1 2 = su4Case2P (k₂ : ℤ) 1 1 2 :=
      congrFun (congrArg Prod.fst heq) 2
    simp only [su4Case2P_apply, su4Case2RawP_apply, su4Case2ChargeMu_k_one, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_two, one_mul, one_pow, mul_one] at hp0 hp2
    by_cases h1 : (3 : ℤ) ∣ (k₁ : ℤ) <;> by_cases h2 : (3 : ℤ) ∣ (k₂ : ℤ)
    · simp only [h1, h2, ↓reduceIte] at hp0
      rcases h1 with ⟨m₁, hm₁⟩
      rcases h2 with ⟨m₂, hm₂⟩
      have hdiv1 : (4 * (k₁ : ℤ) ^ 2 + 3) / 3 = 12 * m₁ ^ 2 + 1 := by
        rw [hm₁]
        have : 4 * (3 * m₁) ^ 2 + 3 = 3 * (12 * m₁ ^ 2 + 1) := by ring
        rw [this, Int.mul_ediv_cancel_left _ (by norm_num)]
      have hdiv2 : (4 * (k₂ : ℤ) ^ 2 + 3) / 3 = 12 * m₂ ^ 2 + 1 := by
        rw [hm₂]
        have : 4 * (3 * m₂) ^ 2 + 3 = 3 * (12 * m₂ ^ 2 + 1) := by ring
        rw [this, Int.mul_ediv_cancel_left _ (by norm_num)]
      rw [hdiv1, hdiv2] at hp0
      have hm_sq : m₁ ^ 2 = m₂ ^ 2 := by omega
      have hm1_pos : 0 ≤ m₁ := by omega
      have hm2_pos : 0 ≤ m₂ := by omega
      have hm_eq : m₁ = m₂ := by nlinarith
      omega
    · simp only [h1, h2, ↓reduceIte] at hp2
      norm_num at hp2
    · simp only [h1, h2, ↓reduceIte] at hp2
      norm_num at hp2
    · simp only [h1, h2, ↓reduceIte, Int.ediv_one] at hp0
      have hk_sq : (k₁ : ℤ) ^ 2 = (k₂ : ℤ) ^ 2 := by omega
      have hk_eq : (k₁ : ℤ) = (k₂ : ℤ) := by nlinarith
      exact Int.ofNat.inj hk_eq

/-! ### Appendix A, Case 3: `SU(5)` with `r₁ = 10`, `r₂ = 5`, `r₃ = 24` -/

/-- Representation dimensions `(10, 5, 24)` for `SU(5)` with `r₁ = Λ²(5) = 10`, `r₂ = 5`,
`r₃ = adj(5) = 24` (`\label{app:A}`, eq. 802). -/
theorem su5_case3_dims :
    ![(repDim (suAntisymRep 5) : ℤ), (repDim (suFundRep 5) : ℤ),
      (repDim (suAdjointRep 5) : ℤ)] = ![10, 5, 24] := by
  simp only [repDim_suAntisymRep, repDim_suFundRep, repDim_suAdjointRep]
  decide

/-- Normalized Dynkin indices `(3, 1, 10)` for `SU(5)` with `r₁ = 10`, `r₂ = 5`, `r₃ = 24`. -/
theorem su5_case3_dynkinIndices :
    HasDynkinIndex (suAntisymRep 5) (suFundTraceForm 5) 3 ∧
    HasDynkinIndex (suFundRep 5) (suFundTraceForm 5) 1 ∧
    HasDynkinIndex (suAdjointRep 5) (suFundTraceForm 5) 10 :=
  ⟨hasDynkinIndex_suAntisymRep 5 (by norm_num), hasDynkinIndex_suFundRep 5,
    hasDynkinIndex_suAdjointRep 5⟩

/-- Specialization of `threeFlavorInfinityConic` to `SU(5)` `(10, 5, 24)` gives
`120 * (525 * X^2 - 2366 * Y^2 - 2028 * Z^2)` (`\label{app:A}`, eq. 805). -/
theorem threeFlavorInfinityConic_su5_case3 (X Y Z : ℤ) :
    threeFlavorInfinityConic 10 3 5 1 24 10 X Y Z =
      120 * (525 * X ^ 2 - 2366 * Y ^ 2 - 2028 * Z ^ 2) := by
  simp only [threeFlavorInfinityConic_apply]
  ring

private lemma sq_mod8_cases (a : ℤ) :
    (a % 2 = 0 ∧ (a ^ 2 % 8 = 0 ∨ a ^ 2 % 8 = 4)) ∨
    (a % 2 ≠ 0 ∧ a ^ 2 % 8 = 1) := by
  have h4 : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  rcases h4 with h0 | h1 | h2 | h3
  · left
    refine ⟨by omega, Or.inl ?_⟩
    have : a = 4 * (a / 4) := by omega
    rw [this]; ring_nf; omega
  · right
    refine ⟨by omega, ?_⟩
    have : a = 4 * (a / 4) + 1 := by omega
    rw [this]; ring_nf; omega
  · left
    refine ⟨by omega, Or.inr ?_⟩
    have : a = 4 * (a / 4) + 2 := by omega
    rw [this]; ring_nf; omega
  · right
    refine ⟨by omega, ?_⟩
    have : a = 4 * (a / 4) + 3 := by omega
    rw [this]; ring_nf; omega

private lemma su5_case3_mod8_all_even {X Y Z : ℤ} (h : 525 * X ^ 2 - 14 * Y ^ 2 - 3 * Z ^ 2 = 0) :
    2 ∣ X ∧ 2 ∣ Y ∧ 2 ∣ Z := by
  rcases sq_mod8_cases X with ⟨hx2, hx8 | hx8⟩ | ⟨_, hx8⟩ <;>
  rcases sq_mod8_cases Y with ⟨hy2, hy8 | hy8⟩ | ⟨_, hy8⟩ <;>
  rcases sq_mod8_cases Z with ⟨hz2, hz8 | hz8⟩ | ⟨_, hz8⟩ <;>
  omega

private lemma su5_case3_reduced_no_nontrivial :
    ∀ (m : ℕ) (X Y Z : ℤ), X.natAbs + Y.natAbs + Z.natAbs ≤ m →
      525 * X ^ 2 - 14 * Y ^ 2 - 3 * Z ^ 2 = 0 → X = 0 ∧ Y = 0 ∧ Z = 0 := by
  intro m
  induction m with
  | zero =>
    intro X Y Z hm _
    omega
  | succ m ih =>
    intro X Y Z hm h
    obtain ⟨⟨X', rfl⟩, ⟨Y', rfl⟩, ⟨Z', rfl⟩⟩ := su5_case3_mod8_all_even h
    have h' : 525 * X' ^ 2 - 14 * Y' ^ 2 - 3 * Z' ^ 2 = 0 := by linarith
    by_cases hzero : X' = 0 ∧ Y' = 0 ∧ Z' = 0
    · rcases hzero with ⟨rfl, rfl, rfl⟩
      simp
    · have hlt : X'.natAbs + Y'.natAbs + Z'.natAbs ≤ m := by omega
      obtain ⟨rfl, rfl, rfl⟩ := ih X' Y' Z' hlt h'
      simp

/-- Appendix A Case 3 (`\label{app:A}`, eqs. 805–807): `525 * X^2 - 2366 * Y^2 - 2028 * Z^2 = 0`
admits only the trivial integer solution `(0, 0, 0)`, proved unconditionally via 13-adic and
2-adic infinite descent. -/
theorem su5_case3_no_nontrivial_solution {X Y Z : ℤ}
    (h : 525 * X ^ 2 - 2366 * Y ^ 2 - 2028 * Z ^ 2 = 0) :
    X = 0 ∧ Y = 0 ∧ Z = 0 := by
  have hdvd13 : (13 : ℤ) ∣ 525 * X ^ 2 := ⟨13 * (14 * Y ^ 2 + 12 * Z ^ 2), by linarith⟩
  have hdvd13_nat : 13 ∣ 525 * X.natAbs ^ 2 := by
    have hnat : (13 : ℤ).natAbs ∣ (525 * X ^ 2).natAbs := Int.natAbs_dvd_natAbs.mpr hdvd13
    simpa [Int.natAbs_mul, Int.natAbs_pow] using hnat
  have hp13 : Nat.Prime 13 := by decide
  have h13X : (13 : ℤ) ∣ X := by
    rcases hp13.dvd_mul.mp hdvd13_nat with h525 | hX2
    · omega
    · exact Int.ofNat_dvd_left.mpr (hp13.dvd_of_dvd_pow hX2)
  obtain ⟨X₁, rfl⟩ := h13X
  have h1 : 525 * X₁ ^ 2 - 14 * Y ^ 2 - 12 * Z ^ 2 = 0 := by linarith
  have h2X : (2 : ℤ) ∣ X₁ := by
    refine ⟨X₁ / 2, ?_⟩
    rcases sq_mod8_cases X₁ with ⟨hx2, _⟩ | ⟨_, hx8⟩
    · omega
    · omega
  obtain ⟨X₂, rfl⟩ := h2X
  have h2 : 1050 * X₂ ^ 2 - 7 * Y ^ 2 - 6 * Z ^ 2 = 0 := by linarith
  have h2Y : (2 : ℤ) ∣ Y := by
    refine ⟨Y / 2, ?_⟩
    rcases sq_mod8_cases Y with ⟨hy2, _⟩ | ⟨_, hy8⟩
    · omega
    · omega
  obtain ⟨Y₂, rfl⟩ := h2Y
  have h3 : 525 * X₂ ^ 2 - 14 * Y₂ ^ 2 - 3 * Z ^ 2 = 0 := by linarith
  obtain ⟨rfl, rfl, rfl⟩ :=
    su5_case3_reduced_no_nontrivial (X₂.natAbs + Y₂.natAbs + Z.natAbs) X₂ Y₂ Z le_rfl h3
  simp

/-- Corollary for `SU(5)` `(10, 5, 24)`: every anomaly-cancelled charge assignment with `p₁ = q₁`
(`W = 0`) is purely vectorlike (`p₁ = q₁ = 0`, `p₂ + q₂ = 0`, `p₃ + q₃ = 0`). -/
theorem su5_case3_W0_no_chiral_solution {p₁ p₂ p₃ q₁ q₂ q₃ : ℤ} (hW : p₁ = q₁)
    (h : IsAnomalyCancelled ![10, 5, 24] ![3, 1, 10] ![p₁, p₂, p₃] ![q₁, q₂, q₃]) :
    p₁ = 0 ∧ q₁ = 0 ∧ p₂ + q₂ = 0 ∧ p₃ + q₃ = 0 := by
  have hX0 : p₁ + q₁ = 0 := by
    by_contra hne
    have hconic := ((threeFlavor_W0_iff_anomalyCancelled (d₁ := 10) (T₁ := 3) (d₂ := 5)
      (T₂ := 1) (d₃ := 24) (T₃ := 10) (p₁ := p₁) (p₂ := p₂) (p₃ := p₃)
      (q₁ := q₁) (q₂ := q₂) (q₃ := q₃) (by norm_num) hW hne).mp h).2.2
    rw [threeFlavorInfinityConic_su5_case3] at hconic
    have hq : 525 * (p₁ + q₁) ^ 2 - 2366 * (p₂ - q₂) ^ 2 - 2028 * (p₃ - q₃) ^ 2 = 0 := by omega
    exact hne (su5_case3_no_nontrivial_solution hq).1
  rw [isAnomalyCancelled_def] at h
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Matrix.cons_val_succ] at h
  refine ⟨by linarith, by linarith, by omega, by omega⟩

end Papers.arxiv_2205_03428
