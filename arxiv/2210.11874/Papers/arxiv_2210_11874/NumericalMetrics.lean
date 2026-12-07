module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Natali, Geert Leus, "Blind
   Polynomial Regression", arXiv:2210.11874 (v2), https://arxiv.org/abs/2210.11874. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_11874.Model
public import Papers.arxiv_2210_11874.SubspaceSCP

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Section 4: Normalized Error Modulo Pascal (PNE), Signal Reconstruction, and Non-Vacuity Witnesses

This module formalizes the evaluation metric and sampling grid from Section 4 of
`arXiv:2210.11874v2` (Alberto Natali and Geert Leus, "Blind Polynomial Regression"), connects
zero subspace fitting cost to vanishing Normalized Error modulo Pascal (`PNE`), and establishes
concrete non-vacuity witnesses for the main identifiability, subspace-recovery, and strict SCP
descent theorems under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2210.11874».uniformSampleGrid`,
  `Papers.«arxiv-2210.11874».uniformSampleGrid_def`,
  `Papers.«arxiv-2210.11874».uniformSampleGrid_apply`,
  `Papers.«arxiv-2210.11874».uniformSampleGrid_succ_sub`,
  `Papers.«arxiv-2210.11874».uniformSampleGrid_zero`,
  `Papers.«arxiv-2210.11874».uniformSampleGrid_last`,
  `Papers.«arxiv-2210.11874».strictMono_jittered_of_lt_one`,
  `Papers.«arxiv-2210.11874».exists_overlap_jittered_of_one_le`: uniform sampling grid
  `u_n = -3 + n * T` on `[-3, 3]` with period `T = 6 / (N - 1)`, endpoints `u_0 = -3` and
  `u_{N-1} = 3`, and the sharp jitter non-overlap threshold `δ < 1` vs. `1 ≤ δ`
  (`04-numerical.tex:31, 50`).
- `Papers.«arxiv-2210.11874».pascalNormalizedError`: Normalized Error modulo Pascal
  `PNE(xHat, x) = ⨅ (t₀, t₁), ‖x - (t₀ 1 + t₁ xHat)‖₂ / (N * T)` (Eq. (19),
  `\label{eq:pascal-error}`, `04-numerical.tex:41`), together with non-negativity
  (`pascalNormalizedError_nonneg`), global minimizer attainment
  (`exists_isMinOn_pascalNormalizedError`), and exact affine-equivalence characterization
  (`pascalNormalizedError_eq_zero_iff_isAffineImage`).
- `Papers.«arxiv-2210.11874».pascalNormalizedError_eq_zero_of_subspaceCost_eq_zero_and_nonconst`:
  any non-constant zero-cost estimate `xHat` of `subspaceCost (orthoCompProj U) K` achieves
  `pascalNormalizedError T xHat xTrue = 0`.
- `Papers.«arxiv-2210.11874».errata_const_estimate_zero_cost_nonzero_pne`: contrast showing that a
  constant estimate `xHat = fun _ ↦ c` achieves `subspaceCost (orthoCompProj U) K xHat = 0` yet
  has strictly positive `pascalNormalizedError T xHat xTrue`.
- `Papers.«arxiv-2210.11874».reconstructedPolySamples`,
  `Papers.«arxiv-2210.11874».reconstructedPolySamples_def`,
  `Papers.«arxiv-2210.11874».reconstructedPolySamples_eq_of_isAffineImage`: exact recovery of
  `Y_hat = V(xHat) V(xHat)† Y = Y` up to non-degenerate Pascal ambiguity (`04-numerical.tex:53`).
- `Papers.«arxiv-2210.11874».joint_identifiability_and_zero_cost_witness`,
  `Papers.«arxiv-2210.11874».strict_scp_descent_witness`: concrete rational/real witnesses
  demonstrating joint non-vacuity of all hypotheses in `identifiability_of_blindPolyFactorization`,
  `subspaceCost_eq_zero_and_nonconst_iff`, `pascalNormalizedError_eq_zero_iff_isAffineImage`, and
  `subspaceCost_scpIterate_succ_lt`.

## Source correspondence

- Section 4 ("Numerical Results", Eq. (19), `\label{eq:pascal-error}`, `04-numerical.tex:27-54`):
  `uniformSampleGrid`, `uniformSampleGrid_def`, `uniformSampleGrid_apply`,
  `uniformSampleGrid_succ_sub`, `uniformSampleGrid_zero`, `uniformSampleGrid_last`,
  `strictMono_jittered_of_lt_one`, `exists_overlap_jittered_of_one_le`, `pascalNormalizedError`,
  `pascalNormalizedError_nonneg`, `exists_isMinOn_pascalNormalizedError`,
  `pascalNormalizedError_eq_zero_iff_isAffineImage`,
  `pascalNormalizedError_eq_zero_of_subspaceCost_eq_zero_and_nonconst`,
  `errata_const_estimate_zero_cost_nonzero_pne`, `reconstructedPolySamples`,
  `reconstructedPolySamples_def`, `reconstructedPolySamples_eq_of_isAffineImage`.
-/

@[expose] public section

namespace Papers.arxiv_2210_11874

open scoped Matrix InnerProductSpace

/-! ### 1. Uniform sampling grid and Normalized Error modulo Pascal (PNE) -/

section PascalNormalizedError

/-- Uniform sampling grid `u_n = -3 + n * T` on `[-3, 3]` with period `T = 6 / (N - 1)`. -/
noncomputable def uniformSampleGrid (N : ℕ) : Fin N → ℝ :=
  fun n ↦ -3 + (n : ℝ) * (6 / ((N : ℝ) - 1))

/-- Definitional expansion of `uniformSampleGrid`. -/
theorem uniformSampleGrid_def (N : ℕ) :
    uniformSampleGrid N = fun n : Fin N ↦ -3 + (n : ℝ) * (6 / ((N : ℝ) - 1)) :=
  rfl

/-- Coordinate formula for `uniformSampleGrid`. -/
@[simp]
theorem uniformSampleGrid_apply (N : ℕ) (n : Fin N) :
    uniformSampleGrid N n = -3 + (n : ℝ) * (6 / ((N : ℝ) - 1)) :=
  rfl

/-- Adjacent samples of `uniformSampleGrid N` have constant spacing `T = 6 / (N - 1)`. -/
theorem uniformSampleGrid_succ_sub {N : ℕ} (n : Fin N) (hn : (n : ℕ) + 1 < N) :
    uniformSampleGrid N ⟨(n : ℕ) + 1, hn⟩ - uniformSampleGrid N n = 6 / ((N : ℝ) - 1) := by
  simp only [uniformSampleGrid_apply, Nat.cast_add, Nat.cast_one]
  ring

/-- The first sample of `uniformSampleGrid N` is `-3` whenever `0 < N`. -/
theorem uniformSampleGrid_zero {N : ℕ} (hN : 0 < N) :
    uniformSampleGrid N ⟨0, hN⟩ = -3 := by
  simp [uniformSampleGrid_apply]

/-- The last sample of `uniformSampleGrid N` is `3` whenever `2 ≤ N`. -/
theorem uniformSampleGrid_last {N : ℕ} (hN : 2 ≤ N) :
    uniformSampleGrid N ⟨N - 1, by omega⟩ = 3 := by
  have hN1 : ((N : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN
    linarith
  simp only [uniformSampleGrid_apply, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  field_simp [hN1]
  ring

/-- Jittered uniform samples `u n + j n` remain strictly increasing whenever the jitter amplitude
satisfies `|j n| ≤ δ * T / 2` with `δ < 1` and positive grid spacing `T`. -/
theorem strictMono_jittered_of_lt_one {N : ℕ} {u j : Fin N → ℝ} {T δ : ℝ}
    (hT : 0 < T) (hδ : δ < 1)
    (hu : ∀ (n : Fin N) (hn : (n : ℕ) + 1 < N), u ⟨(n : ℕ) + 1, hn⟩ - u n = T)
    (hj : ∀ n : Fin N, |j n| ≤ δ * T / 2) :
    StrictMono (fun n : Fin N ↦ u n + j n) := by
  cases N with
  | zero =>
    intro a
    exact a.elim0
  | succ M =>
    rw [Fin.strictMono_iff_lt_succ]
    intro n
    have hstep : u n.succ - u n.castSucc = T := hu n.castSucc (Nat.succ_lt_succ n.isLt)
    have hj0 := abs_le.mp (hj n.castSucc)
    have hj1 := abs_le.mp (hj n.succ)
    have hpos : 0 < (1 - δ) * T := mul_pos (sub_pos.mpr hδ) hT
    linarith

/-- Whenever `1 ≤ δ`, there exists an admissible jitter `|j n| ≤ δ * T / 2` causing adjacent
jittered samples to overlap (`u 1 + j 1 ≤ u 0 + j 0`). -/
theorem exists_overlap_jittered_of_one_le {N : ℕ} (hN : 2 ≤ N) {u : Fin N → ℝ} {T δ : ℝ}
    (hT : 0 < T) (hδ : 1 ≤ δ)
    (hu : ∀ (n : Fin N) (hn : (n : ℕ) + 1 < N), u ⟨(n : ℕ) + 1, hn⟩ - u n = T) :
    ∃ j : Fin N → ℝ, (∀ n : Fin N, |j n| ≤ δ * T / 2) ∧
      u ⟨1, by omega⟩ + j ⟨1, by omega⟩ ≤ u ⟨0, by omega⟩ + j ⟨0, by omega⟩ := by
  refine ⟨fun n ↦ if (n : ℕ) = 0 then δ * T / 2 else -(δ * T / 2), ?_, ?_⟩
  · intro n
    have hnonneg : 0 ≤ δ * T / 2 := by positivity
    dsimp only
    split_ifs
    · rw [abs_of_nonneg hnonneg]
    · rw [abs_neg, abs_of_nonneg hnonneg]
  · have hstep : u ⟨1, by omega⟩ - u ⟨0, by omega⟩ = T :=
      hu ⟨0, by omega⟩ (by change 0 + 1 < N; omega)
    dsimp only
    simp only [Nat.one_ne_zero, ↓reduceIte]
    have hle : T ≤ δ * T := by nlinarith
    linarith

/-- Normalized Error modulo Pascal
`PNE(xHat, x) = ⨅ (t₀, t₁), ‖x - (t₀ 1 + t₁ xHat)‖₂ / (N * T)`. -/
noncomputable def pascalNormalizedError {N : ℕ} (T : ℝ) (xHat x : Fin N → ℝ) : ℝ :=
  ⨅ p : ℝ × ℝ,
    ‖(EuclideanSpace.equiv (Fin N) ℝ).symm (fun i ↦ x i - (p.1 + p.2 * xHat i))‖ /
      ((N : ℝ) * T)

/-- Definitional expansion of `pascalNormalizedError`. -/
theorem pascalNormalizedError_def {N : ℕ} (T : ℝ) (xHat x : Fin N → ℝ) :
    pascalNormalizedError T xHat x =
      ⨅ p : ℝ × ℝ,
        ‖(EuclideanSpace.equiv (Fin N) ℝ).symm (fun i ↦ x i - (p.1 + p.2 * xHat i))‖ /
          ((N : ℝ) * T) :=
  rfl

/-- For `0 ≤ T`, `pascalNormalizedError T xHat x` is nonnegative. -/
theorem pascalNormalizedError_nonneg {N : ℕ} {T : ℝ} (hT : 0 ≤ T) (xHat x : Fin N → ℝ) :
    0 ≤ pascalNormalizedError T xHat x :=
  Real.iInf_nonneg fun _ ↦ div_nonneg (norm_nonneg _) (by positivity)

private lemma exists_min_affine_sum_sq {N : ℕ} (hN : 0 < N) (xHat x : Fin N → ℝ) :
    ∃ pStar : ℝ × ℝ, ∀ p : ℝ × ℝ,
      ∑ i : Fin N, (x i - (pStar.1 + pStar.2 * xHat i)) ^ 2 ≤
        ∑ i : Fin N, (x i - (p.1 + p.2 * xHat i)) ^ 2 := by
  let S₁ : ℝ := (N : ℝ)
  let Sx : ℝ := ∑ i : Fin N, xHat i
  let Sy : ℝ := ∑ i : Fin N, x i
  let Sxx : ℝ := ∑ i : Fin N, (xHat i) ^ 2
  let Sxy : ℝ := ∑ i : Fin N, xHat i * x i
  let Δ : ℝ := S₁ * Sxx - Sx ^ 2
  have hS₁ : 0 < S₁ := Nat.cast_pos.mpr hN
  by_cases hΔ : Δ = 0
  · let μx : ℝ := Sx / S₁
    let μy : ℝ := Sy / S₁
    have hsum_sq : ∑ i : Fin N, (xHat i - μx) ^ 2 = 0 := by
      have hid : ∑ i : Fin N, (xHat i - μx) ^ 2 = Δ / S₁ := by
        have hexp : ∑ i : Fin N, (xHat i - μx) ^ 2 =
            Sxx - 2 * μx * Sx + S₁ * μx ^ 2 := by
          simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
          rw [← Finset.mul_sum]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          dsimp [Sxx, Sx, S₁]
          ring
        rw [hexp]
        dsimp [Δ, μx]
        field_simp [hS₁.ne']
        ring
      rw [hid, hΔ, zero_div]
    have hxHat_const : ∀ i : Fin N, xHat i = μx := by
      intro i
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (xHat j - μx))).mp
        hsum_sq i (Finset.mem_univ i)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp h0)
    refine ⟨(μy, 0), fun p ↦ ?_⟩
    let c : ℝ := p.1 + p.2 * μx
    have hres_y : ∑ i : Fin N, (x i - μy) = 0 := by
      simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      dsimp [Sy, μy, S₁]
      field_simp [hS₁.ne']
      ring
    have hdecomp : ∑ i : Fin N, (x i - (p.1 + p.2 * xHat i)) ^ 2 =
        (∑ i : Fin N, (x i - μy) ^ 2) +
          2 * (μy - c) * (∑ i : Fin N, (x i - μy)) + S₁ * (μy - c) ^ 2 := by
      have hterm : ∀ i : Fin N,
          (x i - (p.1 + p.2 * xHat i)) ^ 2 =
            (x i - μy) ^ 2 + 2 * (μy - c) * (x i - μy) + (μy - c) ^ 2 := by
        intro i
        rw [hxHat_const i]
        dsimp [c]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul]
      dsimp [S₁]
    rw [hdecomp, hres_y]
    simp only [zero_mul, mul_zero, add_zero, le_add_iff_nonneg_right]
    positivity
  · let t₀ : ℝ := (Sxx * Sy - Sx * Sxy) / Δ
    let t₁ : ℝ := (S₁ * Sxy - Sx * Sy) / Δ
    have hnorm1 : ∑ i : Fin N, (x i - (t₀ + t₁ * xHat i)) = 0 := by
      simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      change Sy - (S₁ * t₀ + t₁ * Sx) = 0
      dsimp [t₀, t₁]
      field_simp [hΔ]
      dsimp [Δ]
      ring
    have hnorm2 : ∑ i : Fin N, xHat i * (x i - (t₀ + t₁ * xHat i)) = 0 := by
      have hexp : ∑ i : Fin N, xHat i * (x i - (t₀ + t₁ * xHat i)) =
          Sxy - (t₀ * Sx + t₁ * Sxx) := by
        have hterm : ∀ i : Fin N,
            xHat i * (x i - (t₀ + t₁ * xHat i)) =
              xHat i * x i - t₀ * xHat i - t₁ * (xHat i) ^ 2 := fun i ↦ by ring
        simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
        dsimp [Sxy, Sx, Sxx]
        ring
      rw [hexp]
      dsimp [t₀, t₁]
      field_simp [hΔ]
      dsimp [Δ]
      ring
    refine ⟨(t₀, t₁), fun p ↦ ?_⟩
    have hdecomp : ∑ i : Fin N, (x i - (p.1 + p.2 * xHat i)) ^ 2 =
        (∑ i : Fin N, (x i - (t₀ + t₁ * xHat i)) ^ 2) +
          2 * ((t₀ - p.1) * (∑ i : Fin N, (x i - (t₀ + t₁ * xHat i))) +
            (t₁ - p.2) * (∑ i : Fin N, xHat i * (x i - (t₀ + t₁ * xHat i)))) +
          ∑ i : Fin N, ((t₀ - p.1) + (t₁ - p.2) * xHat i) ^ 2 := by
      have hterm : ∀ i : Fin N,
          (x i - (p.1 + p.2 * xHat i)) ^ 2 =
            (x i - (t₀ + t₁ * xHat i)) ^ 2 +
              2 * ((t₀ - p.1) * (x i - (t₀ + t₁ * xHat i)) +
                (t₁ - p.2) * (xHat i * (x i - (t₀ + t₁ * xHat i)))) +
              ((t₀ - p.1) + (t₁ - p.2) * xHat i) ^ 2 := fun i ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      congr 1
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hdecomp, hnorm1, hnorm2]
    simp only [mul_zero, add_zero, le_add_iff_nonneg_right]
    exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _

/-- For `0 < N` and `0 < T`, the affine least-squares infimum defining `pascalNormalizedError`
is attained at some `pStar : ℝ × ℝ`. -/
theorem exists_isMinOn_pascalNormalizedError {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (xHat x : Fin N → ℝ) :
    ∃ pStar : ℝ × ℝ,
      IsMinOn
        (fun p : ℝ × ℝ ↦
          ‖(EuclideanSpace.equiv (Fin N) ℝ).symm (fun i ↦ x i - (p.1 + p.2 * xHat i))‖ /
            ((N : ℝ) * T))
        Set.univ pStar := by
  obtain ⟨pStar, hpStar⟩ := exists_min_affine_sum_sq hN xHat x
  have hNT : 0 < (N : ℝ) * T := by positivity
  refine ⟨pStar, fun p _ ↦ ?_⟩
  rw [Set.mem_ofPred_eq]
  dsimp only
  refine div_le_div_of_nonneg_right ?_ hNT.le
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
    PiLp.norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs, sq_abs]
  exact hpStar p

/-- For `0 < N` and `0 < T`, `pascalNormalizedError T xHat x` vanishes if and only if `x` is an
affine transformation `i ↦ t₀ + t₁ * xHat i` of `xHat`. -/
theorem pascalNormalizedError_eq_zero_iff_isAffineImage {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (xHat x : Fin N → ℝ) :
    pascalNormalizedError T xHat x = 0 ↔ ∃ t₀ t₁ : ℝ, x = fun i ↦ t₀ + t₁ * xHat i := by
  have hNT : 0 < (N : ℝ) * T := by positivity
  constructor
  · intro hpne
    obtain ⟨pStar, hpStar⟩ := exists_isMinOn_pascalNormalizedError hN hT xHat x
    have hbdd : BddBelow (Set.range fun p : ℝ × ℝ ↦
        ‖(EuclideanSpace.equiv (Fin N) ℝ).symm (fun i ↦ x i - (p.1 + p.2 * xHat i))‖ /
          ((N : ℝ) * T)) :=
      ⟨0, Set.forall_mem_range.mpr fun _ ↦ div_nonneg (norm_nonneg _) hNT.le⟩
    have hle : ‖(EuclideanSpace.equiv (Fin N) ℝ).symm
        (fun i ↦ x i - (pStar.1 + pStar.2 * xHat i))‖ / ((N : ℝ) * T) ≤
        pascalNormalizedError T xHat x :=
      le_ciInf fun p ↦ hpStar (Set.mem_univ p)
    rw [hpne] at hle
    have hnonneg : 0 ≤ ‖(EuclideanSpace.equiv (Fin N) ℝ).symm
        (fun i ↦ x i - (pStar.1 + pStar.2 * xHat i))‖ / ((N : ℝ) * T) :=
      div_nonneg (norm_nonneg _) hNT.le
    have h0 : ‖(EuclideanSpace.equiv (Fin N) ℝ).symm
        (fun i ↦ x i - (pStar.1 + pStar.2 * xHat i))‖ / ((N : ℝ) * T) = 0 :=
      le_antisymm hle hnonneg
    have hnorm0 : ‖(EuclideanSpace.equiv (Fin N) ℝ).symm
        (fun i ↦ x i - (pStar.1 + pStar.2 * xHat i))‖ = 0 :=
      (div_eq_zero_iff.mp h0).resolve_right hNT.ne'
    have hvec0 : (EuclideanSpace.equiv (Fin N) ℝ).symm
        (fun i ↦ x i - (pStar.1 + pStar.2 * xHat i)) = 0 :=
      norm_eq_zero.mp hnorm0
    refine ⟨pStar.1, pStar.2, ?_⟩
    ext i
    have hi := congr_arg (fun v : EuclideanSpace ℝ (Fin N) ↦ v i) hvec0
    exact sub_eq_zero.mp hi
  · rintro ⟨t₀, t₁, rfl⟩
    refine le_antisymm ?_ (pascalNormalizedError_nonneg hT.le xHat _)
    have hbdd : BddBelow (Set.range fun p : ℝ × ℝ ↦
        ‖(EuclideanSpace.equiv (Fin N) ℝ).symm
          (fun i ↦ (t₀ + t₁ * xHat i) - (p.1 + p.2 * xHat i))‖ / ((N : ℝ) * T)) :=
      ⟨0, Set.forall_mem_range.mpr fun _ ↦ div_nonneg (norm_nonneg _) hNT.le⟩
    have hle := ciInf_le hbdd (t₀, t₁)
    have hzero : ‖(EuclideanSpace.equiv (Fin N) ℝ).symm
        (fun i : Fin N ↦ (t₀ + t₁ * xHat i) - (t₀ + t₁ * xHat i))‖ / ((N : ℝ) * T) = 0 := by
      have hv : (EuclideanSpace.equiv (Fin N) ℝ).symm
          (fun i : Fin N ↦ (t₀ + t₁ * xHat i) - (t₀ + t₁ * xHat i)) = 0 := by
        ext i
        simp
      rw [hv, norm_zero, zero_div]
    exact hle.trans_eq hzero

/-- Any non-constant zero-cost solution `xHat` of `subspaceCost (orthoCompProj U) K` achieves
zero Normalized Error modulo Pascal (`pascalNormalizedError T xHat xTrue = 0`). -/
theorem pascalNormalizedError_eq_zero_of_subspaceCost_eq_zero_and_nonconst {N L K : ℕ}
    (hK : 2 ≤ K) (hN : (K - 1) ^ 2 < N) {xTrue : Fin N → ℝ} (hxTrue : Function.Injective xTrue)
    {Y : Matrix (Fin N) (Fin L) ℝ} {W : Matrix (Fin K) (Fin L) ℝ}
    (hW : W.rank = K) (hYW : Y = Matrix.vandermondeMat xTrue K * W)
    {U : Matrix (Fin N) (Fin K) ℝ} {σ : Fin K → ℝ} {Z : Matrix (Fin L) (Fin K) ℝ}
    (hZ : Z.IsOrthonormalCols) (hσ : ∀ k, 0 < σ k)
    (hY : Y = U * Matrix.diagonal σ * Zᵀ) {T : ℝ} (hT : 0 < T)
    {xHat : Fin N → ℝ} (hcost : subspaceCost (orthoCompProj U) K xHat = 0)
    (hnc : ¬ ∃ c : ℝ, xHat = fun _ ↦ c) :
    pascalNormalizedError T xHat xTrue = 0 := by
  have hNpos : 0 < N := lt_of_le_of_lt (Nat.zero_le _) hN
  obtain ⟨t₀, t₁, ht₁, hxHat⟩ :=
    (subspaceCost_eq_zero_and_nonconst_iff hK hN hxTrue hW hYW hZ hσ hY xHat).mp ⟨hcost, hnc⟩
  rw [pascalNormalizedError_eq_zero_iff_isAffineImage hNpos hT]
  refine ⟨-t₀ / t₁, t₁⁻¹, ?_⟩
  ext i
  rw [hxHat]
  field_simp [ht₁]
  ring

/-- A constant vector `xHat = fun _ ↦ c` achieves `subspaceCost (orthoCompProj U) K xHat = 0`, yet
has strictly positive Normalized Error modulo Pascal `0 < pascalNormalizedError T xHat xTrue`. -/
theorem errata_const_estimate_zero_cost_nonzero_pne {N L K : ℕ}
    (hK : 2 ≤ K) (hN : (K - 1) ^ 2 < N) {xTrue : Fin N → ℝ} (hxTrue : Function.Injective xTrue)
    {Y : Matrix (Fin N) (Fin L) ℝ} {W : Matrix (Fin K) (Fin L) ℝ}
    (hW : W.rank = K) (hYW : Y = Matrix.vandermondeMat xTrue K * W)
    {U : Matrix (Fin N) (Fin K) ℝ} {σ : Fin K → ℝ} {Z : Matrix (Fin L) (Fin K) ℝ}
    (hZ : Z.IsOrthonormalCols) (hσ : ∀ k, 0 < σ k)
    (hY : Y = U * Matrix.diagonal σ * Zᵀ) {T : ℝ} (hT : 0 < T) (c : ℝ) :
    subspaceCost (orthoCompProj U) K (fun _ ↦ c) = 0 ∧
      0 < pascalNormalizedError T (fun _ ↦ c) xTrue := by
  have hNpos : 0 < N := lt_of_le_of_lt (Nat.zero_le _) hN
  refine ⟨?_, ?_⟩
  · exact (subspaceCost_eq_zero_iff hK hN hxTrue hW hYW hZ hσ hY (fun _ ↦ c)).mpr
      ⟨c, 0, by ext i; simp⟩
  · refine lt_of_le_of_ne (pascalNormalizedError_nonneg hT.le _ _) ?_
    intro hpne
    obtain ⟨t₀, t₁, haff⟩ :=
      (pascalNormalizedError_eq_zero_iff_isAffineImage hNpos hT (fun _ ↦ c) xTrue).mp hpne.symm
    have h2N : 2 ≤ N := by
      have h1 : 1 ≤ (K - 1) ^ 2 := one_le_pow₀ (by omega)
      omega
    have h01 : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ := Fin.ext_iff.ne.mpr (by simp)
    have hx01 : xTrue ⟨0, by omega⟩ ≠ xTrue ⟨1, by omega⟩ := hxTrue.ne h01
    have h0 := congr_fun haff ⟨0, by omega⟩
    have h1 := congr_fun haff ⟨1, by omega⟩
    exact hx01 (h0.trans h1.symm)

end PascalNormalizedError

/-! ### 2. Reconstructed polynomial samples and non-vacuity witnesses -/

section ReconstructionAndWitnesses

/-- Reconstructed polynomial observation matrix `Y_hat = V(xHat) * V(xHat).pinv * Y`. -/
noncomputable def reconstructedPolySamples {N L : ℕ} (K : ℕ) (xHat : Fin N → ℝ)
    (Y : Matrix (Fin N) (Fin L) ℝ) : Matrix (Fin N) (Fin L) ℝ :=
  Matrix.vandermondeMat xHat K * ((Matrix.vandermondeMat xHat K).pinv * Y)

/-- Definitional expansion of `reconstructedPolySamples`. -/
theorem reconstructedPolySamples_def {N L : ℕ} (K : ℕ) (xHat : Fin N → ℝ)
    (Y : Matrix (Fin N) (Fin L) ℝ) :
    reconstructedPolySamples K xHat Y =
      Matrix.vandermondeMat xHat K * ((Matrix.vandermondeMat xHat K).pinv * Y) :=
  rfl

/-- When `Y = V(xTrue) * W` with injective `xTrue`, `K ≤ N`, and `xHat = t₀ + t₁ * xTrue`
(`t₁ ≠ 0`), the least-squares reconstruction `reconstructedPolySamples K xHat Y` recovers `Y`
identically. -/
theorem reconstructedPolySamples_eq_of_isAffineImage {N L K : ℕ} (hKN : K ≤ N)
    {xTrue : Fin N → ℝ} (hxTrue : Function.Injective xTrue)
    {W : Matrix (Fin K) (Fin L) ℝ} {Y : Matrix (Fin N) (Fin L) ℝ}
    (hYW : Y = Matrix.vandermondeMat xTrue K * W)
    {t₀ t₁ : ℝ} (ht₁ : t₁ ≠ 0) {xHat : Fin N → ℝ}
    (hxHat : xHat = fun i ↦ t₀ + t₁ * xTrue i) :
    reconstructedPolySamples K xHat Y = Y := by
  have hxHat_inj : Function.Injective xHat := by
    intro i j hij
    rw [hxHat] at hij
    exact hxTrue (mul_left_cancel₀ ht₁ (add_left_cancel hij))
  have hleft_inv : (Matrix.vandermondeMat xHat K).pinv * Matrix.vandermondeMat xHat K = 1 := by
    rw [pinv_vandermondeMat_eq hxHat_inj hKN, Matrix.mul_assoc]
    exact Matrix.nonsing_inv_mul _
      ((Matrix.isUnit_iff_isUnit_det _).mp
        (isUnit_vandermondeMat_transpose_mul_self hxHat_inj hKN))
  let W' : Matrix (Fin K) (Fin L) ℝ := Matrix.genUpperPascal K (-t₀ / t₁) t₁⁻¹ * W
  have hYW' : Y = Matrix.vandermondeMat xHat K * W' := by
    rw [hxHat, ← Matrix.vandermondeMat_mul_genUpperPascal, Matrix.mul_assoc,
      ← Matrix.mul_assoc (Matrix.genUpperPascal K t₀ t₁),
      Matrix.genUpperPascal_mul_inv K ht₁, Matrix.one_mul, hYW]
  rw [reconstructedPolySamples_def, hYW', ← Matrix.mul_assoc (Matrix.vandermondeMat xHat K).pinv,
    hleft_inv, Matrix.one_mul]

/-- Joint non-vacuity witness for `N = 5, K = 3, L = 3`: exhibits concrete `xTrue`, full-rank
`W`, observation matrix `Y = V(xTrue) * W`, economy SVD `(U, σ, Z)`, and non-constant affine
estimate `xHat = 2 + 3 * xTrue` satisfying all hypotheses and conclusions of
`identifiability_of_blindPolyFactorization`, `subspaceCost_eq_zero_and_nonconst_iff`,
`pascalNormalizedError_eq_zero_iff_isAffineImage`, and
`reconstructedPolySamples_eq_of_isAffineImage`. -/
theorem joint_identifiability_and_zero_cost_witness :
    let xTrue : Fin 5 → ℝ := ![0, 1, 2, 3, 4]
    let W : Matrix (Fin 3) (Fin 3) ℝ := 1
    let Y : Matrix (Fin 5) (Fin 3) ℝ := Matrix.vandermondeMat xTrue 3 * W
    let xHat : Fin 5 → ℝ := fun i ↦ 2 + 3 * xTrue i
    ∃ (U : Matrix (Fin 5) (Fin 3) ℝ) (σ : Fin 3 → ℝ) (Z : Matrix (Fin 3) (Fin 3) ℝ)
      (W' : Matrix (Fin 3) (Fin 3) ℝ),
      Function.Injective xTrue ∧
      W.rank = 3 ∧
      IsBlindPolyFactorization Y xHat W' ∧
      IsPascalEquivalent xTrue xHat ∧
      U.IsOrthonormalCols ∧
      Z.IsOrthonormalCols ∧
      (∀ k, 0 < σ k) ∧
      Y = U * Matrix.diagonal σ * Zᵀ ∧
      subspaceCost (orthoCompProj U) 3 xHat = 0 ∧
      ¬ (∃ c : ℝ, xHat = fun _ ↦ c) ∧
      pascalNormalizedError 1 xHat xTrue = 0 ∧
      reconstructedPolySamples 3 xHat Y = Y := by
  intro xTrue W Y xHat
  have hxTrue : Function.Injective xTrue := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [xTrue]
  have hW : W.rank = 3 := by
    dsimp [W]
    rw [Matrix.rank_one, Fintype.card_fin]
  have hV_rk : (Matrix.vandermondeMat xTrue 3).rank = Fintype.card (Fin 3) :=
    (Matrix.rank_vandermondeMat_of_injective hxTrue (by norm_num)).trans (Fintype.card_fin 3).symm
  have hY_rk : Y.rank = 3 := by
    dsimp [Y]
    rw [Matrix.rank_mul_eq_right_of_rank_eq_card _ _ hV_rk, hW]
  obtain ⟨U, σ, Z, hU, hZ, hσ, hY⟩ :=
    exists_economySVD_of_fullRank Y (by norm_num) (by norm_num) hY_rk
  have hPE : IsPascalEquivalent xTrue xHat := ⟨2, 3, by norm_num, rfl⟩
  have hBase : IsBlindPolyFactorization Y xTrue W := rfl
  obtain ⟨W', hFac⟩ := isBlindPolyFactorization_of_isPascalEquivalent hBase hPE
  have hcost_nc :=
    (subspaceCost_eq_zero_and_nonconst_iff (by norm_num) (by norm_num) hxTrue hW rfl hZ hσ hY
      xHat).mpr ⟨2, 3, by norm_num, rfl⟩
  refine ⟨U, σ, Z, W',
    hxTrue, hW, hFac, hPE, hU, hZ, hσ, hY, hcost_nc.1, hcost_nc.2, ?_, ?_⟩
  · exact pascalNormalizedError_eq_zero_of_subspaceCost_eq_zero_and_nonconst
      (by norm_num) (by norm_num) hxTrue hW rfl hZ hσ hY zero_lt_one hcost_nc.1 hcost_nc.2
  · exact reconstructedPolySamples_eq_of_isAffineImage (by norm_num) hxTrue rfl
      (by norm_num : (3 : ℝ) ≠ 0) rfl

/-- Concrete non-convex strict-descent witness for `scpIterate` (`N = 5, K = 3, L = 3` with
`P = orthoCompProj U` from an economy SVD of `Y = V(xTrue) * W`): starting from
`x₀ = ![0, 0, 0, 0, 1]` with trust-region radius `ρ _ = 1`, the gradient is nonzero and the first
SCP step strictly decreases `subspaceCost`. -/
theorem strict_scp_descent_witness :
    let xTrue : Fin 5 → ℝ := ![0, 1, 2, 3, 4]
    let W : Matrix (Fin 3) (Fin 3) ℝ := 1
    let Y : Matrix (Fin 5) (Fin 3) ℝ := Matrix.vandermondeMat xTrue 3 * W
    let x₀ : EuclideanSpace ℝ (Fin 5) := (EuclideanSpace.equiv (Fin 5) ℝ).symm ![0, 0, 0, 0, 1]
    let ρ : ℕ → ℝ := fun _ ↦ 1
    ∃ (U : Matrix (Fin 5) (Fin 3) ℝ) (σ : Fin 3 → ℝ) (Z : Matrix (Fin 3) (Fin 3) ℝ),
      U.IsOrthonormalCols ∧
      Z.IsOrthonormalCols ∧
      (∀ k, 0 < σ k) ∧
      Y = U * Matrix.diagonal σ * Zᵀ ∧
      subspaceCostGrad (orthoCompProj U) 3 x₀ ≠ 0 ∧
      subspaceCost (orthoCompProj U) 3 (scpIterate (orthoCompProj U) 3 x₀ ρ 1) <
        subspaceCost (orthoCompProj U) 3 x₀ := by
  intro xTrue W Y x₀ ρ
  have hxTrue : Function.Injective xTrue := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [xTrue]
  have hW : W.rank = 3 := by
    dsimp [W]
    rw [Matrix.rank_one, Fintype.card_fin]
  have hV_rk : (Matrix.vandermondeMat xTrue 3).rank = Fintype.card (Fin 3) :=
    (Matrix.rank_vandermondeMat_of_injective hxTrue (by norm_num)).trans (Fintype.card_fin 3).symm
  have hY_rk : Y.rank = 3 := by
    dsimp [Y]
    rw [Matrix.rank_mul_eq_right_of_rank_eq_card _ _ hV_rk, hW]
  obtain ⟨U, σ, Z, hU, hZ, hσ, hY⟩ :=
    exists_economySVD_of_fullRank Y (by norm_num) (by norm_num) hY_rk
  have hgrad : subspaceCostGrad (orthoCompProj U) 3 x₀ ≠ 0 := by
    intro h0
    have h4 : subspaceCostGrad (orthoCompProj U) 3 x₀ 4 = 0 := congr_fun h0 4
    rw [subspaceCostGrad_of_isOrthoProj (transpose_orthoCompProj U) (orthoCompProj_mul_self U)]
      at h4
    change Matrix.diag
        (orthoCompProj U * Matrix.vandermondeMat (![0, 0, 0, 0, 1] : Fin 5 → ℝ) 3 *
          (Matrix.polyDerivMatrix ℝ 3)ᵀ *
          (Matrix.vandermondeMat (![0, 0, 0, 0, 1] : Fin 5 → ℝ) 3)ᵀ) 4 = 0 at h4
    have h4_eq :
        Matrix.diag
          (orthoCompProj U * Matrix.vandermondeMat (![0, 0, 0, 0, 1] : Fin 5 → ℝ) 3 *
            (Matrix.polyDerivMatrix ℝ 3)ᵀ *
            (Matrix.vandermondeMat (![0, 0, 0, 0, 1] : Fin 5 → ℝ) 3)ᵀ) 4 =
        3 * orthoCompProj U 4 4 := by
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.vandermondeMat_apply, Matrix.polyDerivMatrix_apply, Fin.sum_univ_five,
        Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.cons_val_four]
      norm_num
      ring
    rw [h4_eq] at h4
    have hP44 : orthoCompProj U 4 4 = 0 := by linarith
    have hsymm : ∀ m : Fin 5, orthoCompProj U m 4 = orthoCompProj U 4 m := fun m ↦ by
      have ht := congrFun (congrFun (transpose_orthoCompProj U) 4) m
      simpa only [Matrix.transpose_apply] using ht
    have hsq_sum : ∑ m : Fin 5, (orthoCompProj U 4 m) ^ 2 = 0 := by
      have hself : (orthoCompProj U * orthoCompProj U) 4 4 = 0 := by
        rwa [orthoCompProj_mul_self U]
      simp only [Matrix.mul_apply] at hself
      simp_rw [hsymm, ← sq] at hself
      exact hself
    have hcol4 : ∀ m : Fin 5, orthoCompProj U m 4 = 0 := by
      intro m
      have h4m : orthoCompProj U 4 m = 0 :=
        sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun r _ ↦ sq_nonneg _)).mp
          hsq_sum m (Finset.mem_univ m))
      exact (hsymm m).trans h4m
    obtain ⟨_, _, C, _, hUC⟩ := orthoCompProj_mul_eq_zero_of_economySVD hZ hσ hY rfl hW
    let c : Fin 3 → ℝ := fun j ↦ ∑ k : Fin 3, C j k * U 4 k
    have hpoly : ∀ m : Fin 5,
        c 0 + c 1 * xTrue m + c 2 * xTrue m ^ 2 = if m = 4 then (1 : ℝ) else 0 := by
      intro m
      have hm := hcol4 m
      rw [orthoCompProj_of_isOrthonormalCols hU, Matrix.sub_apply, Matrix.one_apply,
        Matrix.mul_apply] at hm
      have hsum_eq : ∑ k : Fin 3, U m k * Uᵀ k 4 =
          c 0 + c 1 * xTrue m + c 2 * xTrue m ^ 2 := by
        have hUrow : ∀ k : Fin 3,
            U m k = ∑ j : Fin 3, (Matrix.vandermondeMat xTrue 3) m j * C j k :=
          fun k ↦ by rw [hUC, Matrix.mul_apply]
        simp only [Matrix.transpose_apply, Fin.sum_univ_three, hUrow, Matrix.vandermondeMat_apply,
          c]
        norm_num
        ring
      linarith
    have hp0 := hpoly 0
    have hp1 := hpoly 1
    have hp2 := hpoly 2
    have hp3 := hpoly 3
    have hp4 := hpoly 4
    simp only [xTrue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four] at hp0 hp1 hp2 hp3 hp4
    norm_num at hp0 hp1 hp2 hp3 hp4
    linarith
  exact ⟨U, σ, Z, hU, hZ, hσ, hY, hgrad,
    subspaceCost_scpIterate_succ_lt (orthoCompProj U) 3 x₀ zero_lt_one hgrad⟩

end ReconstructionAndWitnesses

end Papers.arxiv_2210_11874
