module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giorgio Carugno, Pierpaolo Vivo, Francesco
   Coghi, "Graph-combinatorial approach for large deviations of Markov chains", arXiv:2201.00582
   (v1), https://arxiv.org/abs/2201.00582, DOI: https://doi.org/10.1088/1751-8121/ac79e6.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_00582.Defs
public import PaperLib.LinearAlgebra.Matrix.MetzlerSpectral

/-!
# Saddle-Point Spectral Representation, Driven Process, and Legendre–Fenchel Duality

This module formalizes the saddle-point variational analysis of the action functional `λ_N[ν]`
for large deviations of pair empirical occupation measures of discrete-time Markov chains,
establishing the equivalence with the spectral Perron–Frobenius problem for the tilted matrix,
the Doob-transformed driven Markov process, and the Legendre–Fenchel duality with the pair
empirical rate functional under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2201_00582.IsSaddlePoint`: normalization, global balance, positivity, and
  Euler–Lagrange stationarity conditions for critical points `(ν*, ε, η)` of `λ_N`.
* `Papers.arxiv_2201_00582.saddlePoint_rightEigenvector`: right eigenvector identity
  `Π_s *ᵥ (fun i ↦ exp (-η i)) = exp (-ε) • (fun i ↦ exp (-η i))`.
* `Papers.arxiv_2201_00582.saddlePoint_leftEigenvector`: left eigenvector identity
  `(fun i ↦ (∑ k, ν i k) / exp (-η i)) ᵥ* Π_s = exp (-ε) • (fun j ↦ (∑ k, ν j k) / exp (-η j))`.
* `Papers.arxiv_2201_00582.saddlePoint_action_eq_neg_eps`: critical action identity
  `λ_N[ν*] = -ε`.
* `Papers.arxiv_2201_00582.saddlePoint_exp_neg_eps_eq_perronRoot`: identification of `exp (-ε)`
  with `Matrix.perronRoot (tiltedMatrix P s)` via Perron–Frobenius theory.
* `Papers.arxiv_2201_00582.drivenMatrix_eq_doobTransform`,
  `Papers.arxiv_2201_00582.drivenMatrix_isStochasticMatrix`,
  `Papers.arxiv_2201_00582.drivenMatrix_isStationaryMeasure`: Doob-transform representation,
  stochasticity, and stationary occupation measure of the driven transition matrix `\tilde{Π}`.
* `Papers.arxiv_2201_00582.legendreFenchel_action_eq_rateFunctional`: Legendre–Fenchel duality
  identity `∑_{i,j} s_{ij} ν*_{ij} - λ_N[ν*] = H[ν*]`.
* `Papers.arxiv_2201_00582.actionTilting_observable`: specialization of the tilting term `λ₃[ν]`
  to one- and two-point observables `s_{ij} = tilt * f(i, j)`.

## Source correspondence

* `arXiv:2201.00582v2` (`Main_Combinatorial.tex`), lines 367–423: `eq:FinAct`–`eq:l4`,
  `eq:saddle`, `eq:righteigenvectors`, `eq:lefteigenvectors`, `eq:connectionspectral`,
  `eq:DrivenProcess`, and `eq:LegFenSCGF`.

## Formalization Notes

* In `Main_Combinatorial.tex` `eq:saddle` (line 388), the marginal sum on the right-hand side is
  printed as `∑_{k=1}^N ν_{jk}^*` rather than `∑_{k=1}^N ν_{ik}^*`; differentiating `λ₁[ν]`
  with respect to `ν_{ij}` yields `∑_{k=1}^N ν_{ik}^*`, required for `eq:righteigenvectors`–
  `eq:LegFenSCGF`.
* In `Main_Combinatorial.tex` line 402, the dominant eigenvalue of `Π_s` is printed as `e^ε`
  rather than `e^{-ε}` (cf. `eq:righteigenvectors`–`eq:connectionspectral`).
-/

namespace Papers.arxiv_2201_00582

open Finset Matrix ProbabilityTheory Real

public section

private lemma actionGraphEntropy_eq {V : Type*} [Fintype V] (ν : Matrix V V ℝ) :
    actionGraphEntropy ν =
      ∑ i : V, ∑ j : V, ν i j * (Real.log (∑ k : V, ν i k) - Real.log (ν i j)) :=
  rfl

private lemma actionDynamicsEntropy_eq {V : Type*} [Fintype V] (P ν : Matrix V V ℝ) :
    actionDynamicsEntropy P ν = ∑ i : V, ∑ j : V, Real.log (P i j) * ν i j :=
  rfl

private lemma actionTilting_eq {V : Type*} [Fintype V] (s ν : Matrix V V ℝ) :
    actionTilting s ν = ∑ i : V, ∑ j : V, s i j * ν i j :=
  rfl

private lemma actionConstraints_eq {V : Type*} [Fintype V] (ν : Matrix V V ℝ) (ε : ℝ)
    (η : V → ℝ) :
    actionConstraints ν ε η =
      ε * ((∑ i : V, ∑ j : V, ν i j) - 1) +
        ∑ i : V, η i * ((∑ j : V, ν i j) - (∑ j : V, ν j i)) :=
  rfl

section SaddlePoint

variable {V : Type*} [Fintype V]

/-- Saddle-point criticality conditions for the variational action functional `λ_N`:
normalization `∑_{i,j} ν_{ij} = 1`, global balance `∑_j ν_{ij} = ∑_j ν_{ji}`, strict positivity
`0 < ν_{ij}`, and the Euler–Lagrange stationarity equation
`ν_{ij} = (P_s)_{ij} (e^{-η_j} / (e^{-ε} e^{-η_i})) ∑_k ν_{ik}`. -/
@[expose]
def IsSaddlePoint (P s ν : Matrix V V ℝ) (ε : ℝ) (η : V → ℝ) : Prop :=
  (∑ i : V, ∑ j : V, ν i j = 1) ∧
  (∀ i : V, ∑ j : V, ν i j = ∑ j : V, ν j i) ∧
  (∀ i j : V, 0 < ν i j) ∧
  (∀ i j : V,
    ν i j = tiltedMatrix P s i j * (Real.exp (-η j) / (Real.exp (-ε) * Real.exp (-η i))) *
      ∑ k : V, ν i k)

theorem isSaddlePoint_def (P s ν : Matrix V V ℝ) (ε : ℝ) (η : V → ℝ) :
    IsSaddlePoint P s ν ε η =
      ((∑ i : V, ∑ j : V, ν i j = 1) ∧
       (∀ i : V, ∑ j : V, ν i j = ∑ j : V, ν j i) ∧
       (∀ i j : V, 0 < ν i j) ∧
       (∀ i j : V,
         ν i j = tiltedMatrix P s i j * (Real.exp (-η j) / (Real.exp (-ε) * Real.exp (-η i))) *
           ∑ k : V, ν i k)) :=
  rfl

@[simp]
theorem isSaddlePoint_iff (P s ν : Matrix V V ℝ) (ε : ℝ) (η : V → ℝ) :
    IsSaddlePoint P s ν ε η ↔
      (∑ i : V, ∑ j : V, ν i j = 1) ∧
      (∀ i : V, ∑ j : V, ν i j = ∑ j : V, ν j i) ∧
      (∀ i j : V, 0 < ν i j) ∧
      (∀ i j : V,
        ν i j = tiltedMatrix P s i j * (Real.exp (-η j) / (Real.exp (-ε) * Real.exp (-η i))) *
          ∑ k : V, ν i k) :=
  Iff.rfl

theorem IsSaddlePoint.sum_eq_one {P s ν : Matrix V V ℝ} {ε : ℝ} {η : V → ℝ}
    (hsp : IsSaddlePoint P s ν ε η) :
    ∑ i : V, ∑ j : V, ν i j = 1 :=
  hsp.1

theorem IsSaddlePoint.globalBalance {P s ν : Matrix V V ℝ} {ε : ℝ} {η : V → ℝ}
    (hsp : IsSaddlePoint P s ν ε η) (i : V) :
    ∑ j : V, ν i j = ∑ j : V, ν j i :=
  hsp.2.1 i

theorem IsSaddlePoint.pos {P s ν : Matrix V V ℝ} {ε : ℝ} {η : V → ℝ}
    (hsp : IsSaddlePoint P s ν ε η) (i j : V) :
    0 < ν i j :=
  hsp.2.2.1 i j

theorem IsSaddlePoint.stationarity {P s ν : Matrix V V ℝ} {ε : ℝ} {η : V → ℝ}
    (hsp : IsSaddlePoint P s ν ε η) (i j : V) :
    ν i j = tiltedMatrix P s i j * (Real.exp (-η j) / (Real.exp (-ε) * Real.exp (-η i))) *
      ∑ k : V, ν i k :=
  hsp.2.2.2 i j

theorem IsSaddlePoint.nonempty {P s ν : Matrix V V ℝ} {ε : ℝ} {η : V → ℝ}
    (hsp : IsSaddlePoint P s ν ε η) :
    Nonempty V := by
  by_contra hemp
  have hemp' : IsEmpty V := not_nonempty_iff.mp hemp
  have h0 : ∑ i : V, ∑ j : V, ν i j = 0 := by simp
  linarith [hsp.sum_eq_one]

theorem IsSaddlePoint.rowSum_pos {P s ν : Matrix V V ℝ} {ε : ℝ} {η : V → ℝ}
    (hsp : IsSaddlePoint P s ν ε η) (i : V) :
    0 < ∑ k : V, ν i k := by
  obtain ⟨k₀⟩ := hsp.nonempty
  exact Finset.sum_pos (fun k _ ↦ hsp.pos i k) ⟨k₀, Finset.mem_univ k₀⟩

theorem IsSaddlePoint.colSum_pos {P s ν : Matrix V V ℝ} {ε : ℝ} {η : V → ℝ}
    (hsp : IsSaddlePoint P s ν ε η) (j : V) :
    0 < ∑ i : V, ν i j := by
  rw [← hsp.globalBalance j]
  exact hsp.rowSum_pos j

theorem IsSaddlePoint.actionConstraints_eq_zero {P s ν : Matrix V V ℝ} {ε : ℝ} {η : V → ℝ}
    (hsp : IsSaddlePoint P s ν ε η) :
    actionConstraints ν ε η = 0 := by
  rw [actionConstraints_eq, hsp.sum_eq_one]
  simp [hsp.globalBalance]

/-- Right eigenvector equation at a saddle point of `λ_N`:
`Π_s *ᵥ (fun i ↦ exp (-η i)) = exp (-ε) • (fun i ↦ exp (-η i))`. -/
theorem saddlePoint_rightEigenvector {P s ν : Matrix V V ℝ} {ε : ℝ} {η : V → ℝ}
    (hsp : IsSaddlePoint P s ν ε η) :
    tiltedMatrix P s *ᵥ (fun i ↦ Real.exp (-η i)) = Real.exp (-ε) • (fun i ↦ Real.exp (-η i)) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  have hsum : ∑ j : V, ν i j =
      ((∑ k : V, ν i k) / (Real.exp (-ε) * Real.exp (-η i))) *
        ∑ j : V, tiltedMatrix P s i j * Real.exp (-η j) := by
    calc ∑ j : V, ν i j
        = ∑ j : V,
            tiltedMatrix P s i j * (Real.exp (-η j) / (Real.exp (-ε) * Real.exp (-η i))) *
              ∑ k : V, ν i k := by
          refine Finset.sum_congr rfl fun j _ ↦ hsp.stationarity i j
      _ = ∑ j : V,
            ((∑ k : V, ν i k) / (Real.exp (-ε) * Real.exp (-η i))) *
              (tiltedMatrix P s i j * Real.exp (-η j)) := by
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ((∑ k : V, ν i k) / (Real.exp (-ε) * Real.exp (-η i))) *
            ∑ j : V, tiltedMatrix P s i j * Real.exp (-η j) := by
          rw [← Finset.mul_sum]
  have hrow : (∑ k : V, ν i k) ≠ 0 := (hsp.rowSum_pos i).ne'
  have heps : Real.exp (-ε) ≠ 0 := Real.exp_ne_zero (-ε)
  have heta : Real.exp (-η i) ≠ 0 := Real.exp_ne_zero (-η i)
  have hmul : (∑ k : V, ν i k) * (Real.exp (-ε) * Real.exp (-η i)) =
      (∑ k : V, ν i k) * ∑ j : V, tiltedMatrix P s i j * Real.exp (-η j) := by
    calc (∑ k : V, ν i k) * (Real.exp (-ε) * Real.exp (-η i))
        = (((∑ k : V, ν i k) / (Real.exp (-ε) * Real.exp (-η i))) *
            ∑ j : V, tiltedMatrix P s i j * Real.exp (-η j)) *
            (Real.exp (-ε) * Real.exp (-η i)) := by
          rw [← hsum]
      _ = (∑ k : V, ν i k) * ∑ j : V, tiltedMatrix P s i j * Real.exp (-η j) := by
          field_simp [heps, heta]
  exact mul_left_cancel₀ hrow hmul.symm

/-- Left eigenvector equation at a saddle point of `λ_N`:
`(fun i ↦ (∑ k, ν i k) / exp (-η i)) ᵥ* Π_s = exp (-ε) • (fun j ↦ (∑ k, ν j k) / exp (-η j))`. -/
theorem saddlePoint_leftEigenvector {P s ν : Matrix V V ℝ} {ε : ℝ} {η : V → ℝ}
    (hsp : IsSaddlePoint P s ν ε η) :
    (fun i ↦ (∑ k : V, ν i k) / Real.exp (-η i)) ᵥ* tiltedMatrix P s =
      Real.exp (-ε) • (fun j ↦ (∑ k : V, ν j k) / Real.exp (-η j)) := by
  ext j
  simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul]
  have hsum : ∑ i : V, ν i j =
      (Real.exp (-η j) / Real.exp (-ε)) *
        ∑ i : V, ((∑ k : V, ν i k) / Real.exp (-η i)) * tiltedMatrix P s i j := by
    calc ∑ i : V, ν i j
        = ∑ i : V,
            tiltedMatrix P s i j * (Real.exp (-η j) / (Real.exp (-ε) * Real.exp (-η i))) *
              ∑ k : V, ν i k := by
          refine Finset.sum_congr rfl fun i _ ↦ hsp.stationarity i j
      _ = ∑ i : V,
            (Real.exp (-η j) / Real.exp (-ε)) *
              (((∑ k : V, ν i k) / Real.exp (-η i)) * tiltedMatrix P s i j) := by
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (Real.exp (-η j) / Real.exp (-ε)) *
            ∑ i : V, ((∑ k : V, ν i k) / Real.exp (-η i)) * tiltedMatrix P s i j := by
          rw [← Finset.mul_sum]
  have hbal : ∑ i : V, ν i j = ∑ k : V, ν j k := (hsp.globalBalance j).symm
  have heps : Real.exp (-ε) ≠ 0 := Real.exp_ne_zero (-ε)
  have heta : Real.exp (-η j) ≠ 0 := Real.exp_ne_zero (-η j)
  rw [hbal] at hsum
  calc ∑ i : V, ((∑ k : V, ν i k) / Real.exp (-η i)) * tiltedMatrix P s i j
      = (Real.exp (-ε) / Real.exp (-η j)) *
          ((Real.exp (-η j) / Real.exp (-ε)) *
            ∑ i : V, ((∑ k : V, ν i k) / Real.exp (-η i)) * tiltedMatrix P s i j) := by
        field_simp [heps, heta]
    _ = (Real.exp (-ε) / Real.exp (-η j)) * ∑ k : V, ν j k := by
        rw [← hsum]
    _ = Real.exp (-ε) * ((∑ k : V, ν j k) / Real.exp (-η j)) := by
        ring

/-- Critical action value: at a saddle point `(ν*, ε, η)` of `λ_N` for a positive transition
matrix `P`, `λ_N[ν*] = -ε`. -/
theorem saddlePoint_action_eq_neg_eps {P s ν : Matrix V V ℝ} {ε : ℝ} {η : V → ℝ}
    (hsp : IsSaddlePoint P s ν ε η) (hP : ∀ i j : V, 0 < P i j) :
    actionFunctional P s ν ε η = -ε := by
  rw [actionFunctional_def, hsp.actionConstraints_eq_zero, add_zero, actionGraphEntropy_eq,
    actionDynamicsEntropy_eq, actionTilting_eq, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hterm : ∀ i j : V,
      ν i j * (Real.log (∑ k : V, ν i k) - Real.log (ν i j)) +
        Real.log (P i j) * ν i j + s i j * ν i j =
      ν i j * η j - ν i j * η i - ε * ν i j := by
    intro i j
    have hPpos : 0 < P i j := hP i j
    have hrowpos : 0 < ∑ k : V, ν i k := hsp.rowSum_pos i
    have h1 : 0 < P i j * Real.exp (s i j) := mul_pos hPpos (Real.exp_pos (s i j))
    have h2 : 0 < Real.exp (-η j) / (Real.exp (-ε) * Real.exp (-η i)) :=
      div_pos (Real.exp_pos (-η j)) (mul_pos (Real.exp_pos (-ε)) (Real.exp_pos (-η i)))
    have hlogν : Real.log (ν i j) =
        Real.log (P i j) + s i j - η j + ε + η i + Real.log (∑ k : V, ν i k) := by
      have hst := hsp.stationarity i j
      rw [tiltedMatrix_apply] at hst
      rw [hst, Real.log_mul (mul_pos h1 h2).ne' hrowpos.ne', Real.log_mul h1.ne' h2.ne',
        Real.log_mul hPpos.ne' (Real.exp_pos (s i j)).ne',
        Real.log_div (Real.exp_pos (-η j)).ne'
          (mul_pos (Real.exp_pos (-ε)) (Real.exp_pos (-η i))).ne',
        Real.log_mul (Real.exp_pos (-ε)).ne' (Real.exp_pos (-η i)).ne',
        Real.log_exp, Real.log_exp, Real.log_exp, Real.log_exp]
      ring
    rw [hlogν]
    ring
  have hsum_terms :
      ∑ i : V, (∑ j : V, ν i j * (Real.log (∑ k : V, ν i k) - Real.log (ν i j)) +
        ∑ j : V, Real.log (P i j) * ν i j + ∑ j : V, s i j * ν i j) =
      ∑ i : V, ∑ j : V, (ν i j * η j - ν i j * η i - ε * ν i j) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ hterm i j
  rw [hsum_terms]
  simp only [Finset.sum_sub_distrib]
  have hη : ∑ i : V, ∑ j : V, ν i j * η j = ∑ i : V, ∑ j : V, ν i j * η i := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← hsp.globalBalance j]
  have hnorm : ∑ i : V, ∑ j : V, ε * ν i j = ε := by
    simp_rw [← Finset.mul_sum]
    rw [hsp.sum_eq_one, mul_one]
  rw [hη, hnorm]
  ring

/-- Spectral identification of the saddle-point multiplier: when the tilted matrix `Π_s` is
irreducible, `exp (-ε)` equals its Perron–Frobenius root `Matrix.perronRoot (tiltedMatrix P s)`. -/
theorem saddlePoint_exp_neg_eps_eq_perronRoot {P s ν : Matrix V V ℝ} {ε : ℝ} {η : V → ℝ}
    (hirr : (tiltedMatrix P s).IsIrreducible) (hsp : IsSaddlePoint P s ν ε η) :
    Real.exp (-ε) = Matrix.perronRoot (tiltedMatrix P s) := by
  have : Nonempty V := hsp.nonempty
  exact (Matrix.perronRoot_eq_of_isIrreducible_mulVec hirr (Real.exp_pos (-ε)).le
    (fun i ↦ Real.exp_pos (-η i)) (saddlePoint_rightEigenvector hsp)).symm

/-- Dominance of the saddle-point eigenvalue: when `Π_s` is irreducible, `exp (-ε)` is the
strictly dominant eigenvalue of `Π_s`. -/
theorem saddlePoint_isDominantEigenvalue [DecidableEq V] {P s ν : Matrix V V ℝ} {ε : ℝ} {η : V → ℝ}
    (hirr : (tiltedMatrix P s).IsIrreducible) (hsp : IsSaddlePoint P s ν ε η) :
    Matrix.IsDominantEigenvalue (tiltedMatrix P s) (Real.exp (-ε)) := by
  have : Nonempty V := hsp.nonempty
  rw [saddlePoint_exp_neg_eps_eq_perronRoot hirr hsp]
  exact hirr.perronFrobenius_real.2.1

/-- Doob-transform representation of the driven transition matrix
`\tilde{Π}_{ij} = ν*_{ij} / ∑_k ν*_{ik}` at a saddle point `(ν*, ε, η)`. -/
theorem drivenMatrix_eq_doobTransform {P s ν : Matrix V V ℝ} {ε : ℝ} {η : V → ℝ}
    (hsp : IsSaddlePoint P s ν ε η) (i j : V) :
    drivenMatrix ν i j =
      tiltedMatrix P s i j * Real.exp (-η j) / (Real.exp (-ε) * Real.exp (-η i)) := by
  rw [drivenMatrix_apply, hsp.stationarity i j,
    mul_div_cancel_right₀ _ (hsp.rowSum_pos i).ne', mul_div_assoc]

/-- Stochasticity of the driven transition matrix `\tilde{Π}` at a saddle point of `λ_N`. -/
theorem drivenMatrix_isStochasticMatrix {P s ν : Matrix V V ℝ} {ε : ℝ} {η : V → ℝ}
    (hsp : IsSaddlePoint P s ν ε η) :
    ProbabilityTheory.IsStochasticMatrix (drivenMatrix ν) := by
  rw [ProbabilityTheory.isStochasticMatrix_iff]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [drivenMatrix_apply]
    exact div_nonneg (hsp.pos i j).le (hsp.rowSum_pos i).le
  · simp only [drivenMatrix_apply, ← Finset.sum_div]
    exact div_self (hsp.rowSum_pos i).ne'

/-- Stationarity of the marginal occupation measure `μ_i = ∑_k ν*_{ik}` under the driven
transition matrix `\tilde{Π}`. -/
theorem drivenMatrix_isStationaryMeasure {P s ν : Matrix V V ℝ} {ε : ℝ} {η : V → ℝ}
    (hsp : IsSaddlePoint P s ν ε η) :
    ProbabilityTheory.IsStationaryMeasure (drivenMatrix ν) (fun i ↦ ∑ k : V, ν i k) := by
  rw [ProbabilityTheory.isStationaryMeasure_iff]
  ext j
  simp only [Matrix.vecMul, dotProduct, drivenMatrix_apply]
  have hcancel : ∀ i : V, (∑ k : V, ν i k) * (ν i j / ∑ k : V, ν i k) = ν i j := fun i ↦
    mul_div_cancel₀ _ (hsp.rowSum_pos i).ne'
  simp_rw [hcancel]
  exact (hsp.globalBalance j).symm

/-- The pair empirical rate functional of the driven process `\tilde{Π}` vanishes at `ν*`:
`H_{\tilde{Π}}[ν*] = 0`. -/
theorem drivenMatrix_rateFunctional_eq_zero {P s ν : Matrix V V ℝ} {ε : ℝ} {η : V → ℝ}
    (hsp : IsSaddlePoint P s ν ε η) :
    rateFunctional (drivenMatrix ν) ν = 0 := by
  rw [rateFunctional_def]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  rw [drivenMatrix_apply, mul_div_cancel₀ _ (hsp.rowSum_pos i).ne',
    div_self (hsp.pos i j).ne', Real.log_one, mul_zero]

/-- Legendre–Fenchel duality identity at a saddle point `(ν*, ε, η)`:
`∑_{i,j} s_{ij} ν*_{ij} - λ_N[ν*] = H[ν*]`. -/
theorem legendreFenchel_action_eq_rateFunctional {P s ν : Matrix V V ℝ} {ε : ℝ} {η : V → ℝ}
    (hsp : IsSaddlePoint P s ν ε η) (hP : ∀ i j : V, 0 < P i j) :
    (∑ i : V, ∑ j : V, s i j * ν i j) - actionFunctional P s ν ε η = rateFunctional P ν := by
  rw [actionFunctional_def, hsp.actionConstraints_eq_zero, add_zero, actionTilting_eq,
    actionGraphEntropy_eq, actionDynamicsEntropy_eq, rateFunctional_def]
  have hsub :
      (∑ i : V, ∑ j : V, s i j * ν i j) -
        ((∑ i : V, ∑ j : V, ν i j * (Real.log (∑ k : V, ν i k) - Real.log (ν i j))) +
          (∑ i : V, ∑ j : V, Real.log (P i j) * ν i j) +
          ∑ i : V, ∑ j : V, s i j * ν i j) =
      - ((∑ i : V, ∑ j : V, ν i j * (Real.log (∑ k : V, ν i k) - Real.log (ν i j))) +
          ∑ i : V, ∑ j : V, Real.log (P i j) * ν i j) := by
    ring
  rw [hsub, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hμpos : 0 < ∑ k : V, ν i k := hsp.rowSum_pos i
  have hPpos : 0 < P i j := hP i j
  have hνpos : 0 < ν i j := hsp.pos i j
  rw [Real.log_div hνpos.ne' (mul_pos hμpos hPpos).ne', Real.log_mul hμpos.ne' hPpos.ne']
  ring

/-- Scalar observable specialization of the tilting potential `λ₃[ν]`: when `s_{ij} = tilt * f i j`,
`actionTilting s ν = tilt * ∑_{i,j} f(i, j) ν_{ij}`. -/
theorem actionTilting_observable (f : V → V → ℝ) (tilt : ℝ) (ν : Matrix V V ℝ) :
    actionTilting (Matrix.of fun i j ↦ tilt * f i j) ν =
      tilt * ∑ i : V, ∑ j : V, f i j * ν i j := by
  rw [actionTilting_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.of_apply]
  ring

/-- Single-state occupation observable specialization of `actionTilting`: when
`s_{ij} = tilt * g i`, `actionTilting s ν = tilt * ∑_i g(i) ∑_j ν_{ij}`. -/
theorem actionTilting_stateObservable (g : V → ℝ) (tilt : ℝ) (ν : Matrix V V ℝ) :
    actionTilting (Matrix.of fun i _ ↦ tilt * g i) ν =
      tilt * ∑ i : V, g i * ∑ j : V, ν i j := by
  rw [actionTilting_observable (fun i _ ↦ g i) tilt ν]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]

/-- Non-vacuity witness: on a two-state symmetric Markov chain `P_{ij} = 1 / 2` with zero tilt
`s = 0`, the uniform pair measure `ν_{ij} = 1 / 4` and multipliers `ε = 0`, `η = 0` satisfy
`IsSaddlePoint P s ν ε η`. -/
theorem isSaddlePoint_uniform_twoState :
    IsSaddlePoint (Matrix.of fun _ _ : Fin 2 ↦ (1 / 2 : ℝ)) 0
      (Matrix.of fun _ _ : Fin 2 ↦ (1 / 4 : ℝ)) 0 0 := by
  rw [isSaddlePoint_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp
    norm_num
  · intro i
    fin_cases i <;> simp
  · intro i j
    simp
  · intro i j
    simp [tiltedMatrix_apply]

end SaddlePoint

end

end Papers.arxiv_2201_00582
