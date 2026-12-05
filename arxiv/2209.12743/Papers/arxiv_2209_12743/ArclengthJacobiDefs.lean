module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Misha Bialy, "Effective rigidity away from the boundary for centrally-symmetric billiards",
arXiv:2209.12743, https://arxiv.org/abs/2209.12743 (published in Ergodic Theory and Dynamical
Systems, https://doi.org/10.1017/etds.2023.70). Original paper copyright (c) 2022 Misha Bialy,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import PaperLib.Dynamics.Billiard.LocallyMaxOrbit
public import Papers.arxiv_2209_12743.ArclengthBilliard

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Arclength Variational Principle and Discrete Jacobi Definitions

This module defines the Section 1 chord-length variational principle
$\mathcal{L}\{s_n\} = \sum_n L(s_n, s_{n+1})$, locally maximizing orbits $\mathcal{M}_L$, the
discrete $L$-Jacobi operator and quadratic form, backward Riccati slopes, and arclength
vertical/conjugate tangent vectors for Misha Bialy's paper *Effective rigidity away from the
boundary for centrally-symmetric billiards* (`arXiv:2209.12743`).

## Main declarations

- `Papers.arxiv_2209_12743.arclengthFiniteAction`,
  `Papers.arxiv_2209_12743.IsLocallyMaxOrbitL`,
  `Papers.arxiv_2209_12743.locallyMaxSetL`: Section 1 variational principle $\mathcal{L}$ and
  locally maximizing orbit set $\mathcal{M}$ in arclength coordinates.
- `Papers.arxiv_2209_12743.chordJacobiOff`,
  `Papers.arxiv_2209_12743.chordJacobiDiag`,
  `Papers.arxiv_2209_12743.IsChordJacobiField`,
  `Papers.arxiv_2209_12743.chordJacobiQuadForm`,
  `Papers.arxiv_2209_12743.chordGreenSlope`: discrete $L$-Jacobi equation, second-variation
  quadratic form, and backward Riccati slopes.
- `Papers.arxiv_2209_12743.arclengthVerticalVec`,
  `Papers.arxiv_2209_12743.HasNoArclengthConjugatePoints`: vertical tangent vectors and
  conjugate-point condition with respect to the $\{s = \mathrm{const}\}$ foliation.
-/

@[expose] public section

namespace Papers.arxiv_2209_12743

open Filter Function Set Topology

/-! ### Part 1: Section 1 Variational Principle `L` and Locally Maximizing Orbits -/

/-- Finite-segment chord-length action $\mathcal{L}(s_L, x_0, \dots, x_{K-1}, s_R) =
\sum_{j=0}^K L(\tilde{x}_j, \tilde{x}_{j+1})$ with fixed endpoints $s_L, s_R$. -/
noncomputable def arclengthFiniteAction (γ : Geometry.SupportConvexCurve)
    (sL sR : ℝ) {K : ℕ} (x : Fin K → ℝ) : ℝ :=
  ∑ j : Fin (K + 1),
    chordLengthGenFunc γ
      (Dynamics.extendEndpoints sL sR x (Fin.castSucc j))
      (Dynamics.extendEndpoints sL sR x j.succ)

/-- Definitional unfolding of `arclengthFiniteAction`. -/
theorem arclengthFiniteAction_def (γ : Geometry.SupportConvexCurve)
    (sL sR : ℝ) {K : ℕ} (x : Fin K → ℝ) :
    arclengthFiniteAction γ sL sR x =
      ∑ j : Fin (K + 1),
        chordLengthGenFunc γ
          (Dynamics.extendEndpoints sL sR x (Fin.castSucc j))
          (Dynamics.extendEndpoints sL sR x j.succ) :=
  rfl

/-- Evaluation formula for `arclengthFiniteAction`. -/
theorem arclengthFiniteAction_apply (γ : Geometry.SupportConvexCurve)
    (sL sR : ℝ) {K : ℕ} (x : Fin K → ℝ) :
    arclengthFiniteAction γ sL sR x =
      ∑ j : Fin (K + 1),
        chordLengthGenFunc γ
          (Dynamics.extendEndpoints sL sR x (Fin.castSucc j))
          (Dynamics.extendEndpoints sL sR x j.succ) :=
  rfl

/-- For `K = 0`, `arclengthFiniteAction γ sL sR x = chordLengthGenFunc γ sL sR`. -/
theorem arclengthFiniteAction_zero (γ : Geometry.SupportConvexCurve)
    (sL sR : ℝ) (x : Fin 0 → ℝ) :
    arclengthFiniteAction γ sL sR x = chordLengthGenFunc γ sL sR := by
  rw [arclengthFiniteAction_apply, Fin.sum_univ_one]
  change chordLengthGenFunc γ (Dynamics.extendEndpoints sL sR x 0)
    (Dynamics.extendEndpoints sL sR x (Fin.last (0 + 1))) = chordLengthGenFunc γ sL sR
  rw [Dynamics.extendEndpoints_zero, Dynamics.extendEndpoints_last]

/-- For `1 ≤ K`, `arclengthFiniteAction` splits into boundary terms plus interior sum. -/
theorem arclengthFiniteAction_pos (γ : Geometry.SupportConvexCurve)
    (sL sR : ℝ) {K : ℕ} (hK : 1 ≤ K) (x : Fin K → ℝ) :
    arclengthFiniteAction γ sL sR x =
      chordLengthGenFunc γ sL (x ⟨0, by omega⟩) +
        (∑ i : Fin (K - 1),
          chordLengthGenFunc γ (x ⟨i.1, by omega⟩) (x ⟨i.1 + 1, by omega⟩)) +
        chordLengthGenFunc γ (x ⟨K - 1, by omega⟩) sR := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, K = m + 1 := ⟨K - 1, by omega⟩
  rw [arclengthFiniteAction_apply, Fin.sum_univ_succ]
  simp only [Nat.add_one_sub_one]
  have h0 : Dynamics.extendEndpoints sL sR x (Fin.castSucc 0) = sL :=
    Dynamics.extendEndpoints_zero sL sR x
  have h1 : Dynamics.extendEndpoints sL sR x (Fin.succ 0) = x ⟨0, by omega⟩ :=
    Dynamics.extendEndpoints_succ_castSucc sL sR x ⟨0, by omega⟩
  rw [h0, h1, Fin.sum_univ_castSucc]
  have hlast : Dynamics.extendEndpoints sL sR x (Fin.last m).succ.succ = sR :=
    Dynamics.extendEndpoints_last sL sR x
  have hlast' : Dynamics.extendEndpoints sL sR x (Fin.last m).succ.castSucc = x ⟨m, by omega⟩ :=
    Dynamics.extendEndpoints_succ_castSucc sL sR x ⟨m, by omega⟩
  have hinter : (∑ i : Fin m,
      chordLengthGenFunc γ
        (Dynamics.extendEndpoints sL sR x (Fin.castSucc i).succ.castSucc)
        (Dynamics.extendEndpoints sL sR x (Fin.castSucc i).succ.succ)) =
      ∑ i : Fin m, chordLengthGenFunc γ (x ⟨i.1, by omega⟩) (x ⟨i.1 + 1, by omega⟩) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have ha : Dynamics.extendEndpoints sL sR x (Fin.castSucc i).succ.castSucc =
        x ⟨i.1, by omega⟩ :=
      Dynamics.extendEndpoints_succ_castSucc sL sR x ⟨i.1, by omega⟩
    have hb : Dynamics.extendEndpoints sL sR x (Fin.castSucc i).succ.succ =
        x ⟨i.1 + 1, by omega⟩ :=
      Dynamics.extendEndpoints_succ_castSucc sL sR x ⟨i.1 + 1, by omega⟩
    rw [ha, hb]
  rw [hlast, hlast', hinter]
  ring

/-- Section 1 local maximality predicate: an orbit `{z_n}` in `Dynamics.billiardPhaseSpace γ.h`
with arclength sequence `s_n = arclengthCoord γ z_n` is an m-orbit for `L` if every finite
sub-segment `(s_{M+1}, ..., s_{M+K})` (`1 ≤ K`) is a local maximum of `arclengthFiniteAction`. -/
def IsLocallyMaxOrbitL (γ : Geometry.SupportConvexCurve) (z : ℝ × ℝ) : Prop :=
  z ∈ Dynamics.billiardPhaseSpace γ.h ∧
    ∀ (M : ℤ) (K : ℕ), 1 ≤ K →
      IsLocalMax
        (arclengthFiniteAction γ
          (arclengthCoord γ (Dynamics.billiardOrbit γ.h z M))
          (arclengthCoord γ (Dynamics.billiardOrbit γ.h z (M + K + 1))))
        (fun i : Fin K ↦
          arclengthCoord γ (Dynamics.billiardOrbit γ.h z (M + 1 + (i : ℕ))))

/-- Definitional unfolding of `IsLocallyMaxOrbitL`. -/
theorem isLocallyMaxOrbitL_def (γ : Geometry.SupportConvexCurve) (z : ℝ × ℝ) :
    IsLocallyMaxOrbitL γ z =
      (z ∈ Dynamics.billiardPhaseSpace γ.h ∧
        ∀ (M : ℤ) (K : ℕ), 1 ≤ K →
          IsLocalMax
            (arclengthFiniteAction γ
              (arclengthCoord γ (Dynamics.billiardOrbit γ.h z M))
              (arclengthCoord γ (Dynamics.billiardOrbit γ.h z (M + K + 1))))
            (fun i : Fin K ↦
              arclengthCoord γ (Dynamics.billiardOrbit γ.h z (M + 1 + (i : ℕ))))) :=
  rfl

/-- Characterization of `IsLocallyMaxOrbitL`. -/
@[simp, grind =]
theorem isLocallyMaxOrbitL_iff {γ : Geometry.SupportConvexCurve} {z : ℝ × ℝ} :
    IsLocallyMaxOrbitL γ z ↔
      z ∈ Dynamics.billiardPhaseSpace γ.h ∧
        ∀ (M : ℤ) (K : ℕ), 1 ≤ K →
          IsLocalMax
            (arclengthFiniteAction γ
              (arclengthCoord γ (Dynamics.billiardOrbit γ.h z M))
              (arclengthCoord γ (Dynamics.billiardOrbit γ.h z (M + K + 1))))
            (fun i : Fin K ↦
              arclengthCoord γ (Dynamics.billiardOrbit γ.h z (M + 1 + (i : ℕ)))) :=
  Iff.rfl

/-- The set $\mathcal{M}_L \subset \mathbf{A}$ of locally maximizing orbits for `L`. -/
def locallyMaxSetL (γ : Geometry.SupportConvexCurve) : Set (ℝ × ℝ) :=
  {z : ℝ × ℝ | IsLocallyMaxOrbitL γ z}

/-- Definitional unfolding of `locallyMaxSetL`. -/
theorem locallyMaxSetL_def (γ : Geometry.SupportConvexCurve) :
    locallyMaxSetL γ = {z : ℝ × ℝ | IsLocallyMaxOrbitL γ z} :=
  rfl

/-- Membership criterion for `locallyMaxSetL`. -/
@[simp, grind =]
theorem mem_locallyMaxSetL_iff {γ : Geometry.SupportConvexCurve} {z : ℝ × ℝ} :
    z ∈ locallyMaxSetL γ ↔ IsLocallyMaxOrbitL γ z :=
  Iff.rfl

/-- `locallyMaxSetL γ` is contained in `Dynamics.billiardPhaseSpace γ.h`. -/
theorem locallyMaxSetL_subset_phaseSpace (γ : Geometry.SupportConvexCurve) :
    locallyMaxSetL γ ⊆ Dynamics.billiardPhaseSpace γ.h :=
  fun _ hz ↦ hz.1

/-! ### Part 2: Discrete `L`-Jacobi Operator, Quadratic Form, and Riccati Slopes -/

/-- Off-diagonal discrete `L`-Jacobi coefficient $b_n^L = L_{12}(z_n)$. -/
noncomputable def chordJacobiOff (γ : Geometry.SupportConvexCurve) (z : ℝ × ℝ) (n : ℤ) : ℝ :=
  chordL12 γ (Dynamics.billiardOrbit γ.h z n)

/-- Definitional unfolding of `chordJacobiOff`. -/
theorem chordJacobiOff_def (γ : Geometry.SupportConvexCurve) (z : ℝ × ℝ) (n : ℤ) :
    chordJacobiOff γ z n = chordL12 γ (Dynamics.billiardOrbit γ.h z n) :=
  rfl

/-- Evaluation formula for `chordJacobiOff`. -/
@[simp, grind =]
theorem chordJacobiOff_apply (γ : Geometry.SupportConvexCurve) (z : ℝ × ℝ) (n : ℤ) :
    chordJacobiOff γ z n = chordL12 γ (Dynamics.billiardOrbit γ.h z n) :=
  rfl

/-- Strict positivity of `chordJacobiOff γ z n` for `z ∈ Dynamics.billiardPhaseSpace γ.h`. -/
theorem chordJacobiOff_pos (γ : Geometry.SupportConvexCurve) {z : ℝ × ℝ}
    (hz : z ∈ Dynamics.billiardPhaseSpace γ.h) (n : ℤ) :
    0 < chordJacobiOff γ z n := by
  rw [chordJacobiOff_apply]
  exact chordL12_pos γ (Dynamics.billiardOrbit_mem_phaseSpace
    γ.contDiff_h γ.periodic_h γ.radiusOfCurvature_pos hz n)

/-- Diagonal discrete `L`-Jacobi coefficient $a_n^L = L_{22}(z_{n-1}) + L_{11}(z_n)$. -/
noncomputable def chordJacobiDiag (γ : Geometry.SupportConvexCurve) (z : ℝ × ℝ) (n : ℤ) : ℝ :=
  chordL22 γ (Dynamics.billiardOrbit γ.h z (n - 1)) +
    chordL11 γ (Dynamics.billiardOrbit γ.h z n)

/-- Definitional unfolding of `chordJacobiDiag`. -/
theorem chordJacobiDiag_def (γ : Geometry.SupportConvexCurve) (z : ℝ × ℝ) (n : ℤ) :
    chordJacobiDiag γ z n =
      chordL22 γ (Dynamics.billiardOrbit γ.h z (n - 1)) +
        chordL11 γ (Dynamics.billiardOrbit γ.h z n) :=
  rfl

/-- Evaluation formula for `chordJacobiDiag`. -/
@[simp, grind =]
theorem chordJacobiDiag_apply (γ : Geometry.SupportConvexCurve) (z : ℝ × ℝ) (n : ℤ) :
    chordJacobiDiag γ z n =
      chordL22 γ (Dynamics.billiardOrbit γ.h z (n - 1)) +
        chordL11 γ (Dynamics.billiardOrbit γ.h z n) :=
  rfl

/-- Discrete `L`-Jacobi equation $b_{n-1}^L w_{n-1} + a_n^L w_n + b_n^L w_{n+1} = 0$. -/
def IsChordJacobiField (γ : Geometry.SupportConvexCurve) (z : ℝ × ℝ) (w : ℤ → ℝ) : Prop :=
  ∀ n : ℤ,
    chordJacobiOff γ z (n - 1) * w (n - 1) +
      chordJacobiDiag γ z n * w n +
      chordJacobiOff γ z n * w (n + 1) = 0

/-- Definitional unfolding of `IsChordJacobiField`. -/
theorem isChordJacobiField_def (γ : Geometry.SupportConvexCurve) (z : ℝ × ℝ) (w : ℤ → ℝ) :
    IsChordJacobiField γ z w =
      ∀ n : ℤ,
        chordJacobiOff γ z (n - 1) * w (n - 1) +
          chordJacobiDiag γ z n * w n +
          chordJacobiOff γ z n * w (n + 1) = 0 :=
  rfl

/-- Characterization of `IsChordJacobiField`. -/
@[simp, grind =]
theorem isChordJacobiField_iff {γ : Geometry.SupportConvexCurve} {z : ℝ × ℝ} {w : ℤ → ℝ} :
    IsChordJacobiField γ z w ↔
      ∀ n : ℤ,
        chordJacobiOff γ z (n - 1) * w (n - 1) +
          chordJacobiDiag γ z n * w n +
          chordJacobiOff γ z n * w (n + 1) = 0 :=
  Iff.rfl

/-- Second-variation quadratic form of `arclengthFiniteAction` on `K` interior vertices. -/
noncomputable def chordJacobiQuadForm (γ : Geometry.SupportConvexCurve) (z : ℝ × ℝ)
    (M : ℤ) (K : ℕ) (v : Fin K → ℝ) : ℝ :=
  (∑ i : Fin K, chordJacobiDiag γ z (M + 1 + (i : ℕ)) * v i ^ 2) +
    2 * ∑ i : Fin (K - 1),
      chordJacobiOff γ z (M + 1 + (i : ℕ)) *
        v ⟨i.1, by omega⟩ * v ⟨i.1 + 1, by omega⟩

/-- Definitional unfolding of `chordJacobiQuadForm`. -/
theorem chordJacobiQuadForm_def (γ : Geometry.SupportConvexCurve) (z : ℝ × ℝ)
    (M : ℤ) (K : ℕ) (v : Fin K → ℝ) :
    chordJacobiQuadForm γ z M K v =
      (∑ i : Fin K, chordJacobiDiag γ z (M + 1 + (i : ℕ)) * v i ^ 2) +
        2 * ∑ i : Fin (K - 1),
          chordJacobiOff γ z (M + 1 + (i : ℕ)) *
            v ⟨i.1, by omega⟩ * v ⟨i.1 + 1, by omega⟩ :=
  rfl

/-- For `K = 0`, `chordJacobiQuadForm γ z M 0 v = 0`. -/
@[simp]
theorem chordJacobiQuadForm_zero_len (γ : Geometry.SupportConvexCurve) (z : ℝ × ℝ)
    (M : ℤ) (v : Fin 0 → ℝ) :
    chordJacobiQuadForm γ z M 0 v = 0 := by
  simp [chordJacobiQuadForm_def]

/-- For `K = 1`, `chordJacobiQuadForm γ z M 1 v = chordJacobiDiag γ z (M + 1) * v 0 ^ 2`. -/
@[simp]
theorem chordJacobiQuadForm_one_len (γ : Geometry.SupportConvexCurve) (z : ℝ × ℝ)
    (M : ℤ) (v : Fin 1 → ℝ) :
    chordJacobiQuadForm γ z M 1 v = chordJacobiDiag γ z (M + 1) * v 0 ^ 2 := by
  simp [chordJacobiQuadForm_def]

/-- Right-extension identity for `chordJacobiQuadForm` from `k + 1` to `k + 2`. -/
theorem chordJacobiQuadForm_succ_right (γ : Geometry.SupportConvexCurve) (z : ℝ × ℝ)
    (M : ℤ) (k : ℕ) (v : Fin (k + 2) → ℝ) :
    chordJacobiQuadForm γ z M (k + 2) v =
      chordJacobiQuadForm γ z M (k + 1) (fun i ↦ v (Fin.castSucc i)) +
        2 * chordJacobiOff γ z (M + 1 + (k : ℤ)) *
          v ⟨k, by omega⟩ * v (Fin.last (k + 1)) +
        chordJacobiDiag γ z (M + 2 + (k : ℤ)) * v (Fin.last (k + 1)) ^ 2 := by
  simp only [chordJacobiQuadForm_def, Nat.add_one_sub_one]
  conv_lhs =>
    arg 1
    rw [Fin.sum_univ_castSucc]
  conv_lhs =>
    arg 2
    arg 2
    rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  have hlast_diag : chordJacobiDiag γ z (M + 1 + ((k + 1 : ℕ) : ℤ)) =
      chordJacobiDiag γ z (M + 2 + (k : ℤ)) := by
    push_cast; ring
  rw [hlast_diag]
  change (∑ i : Fin (k + 1),
      chordJacobiDiag γ z (M + 1 + (i : ℕ)) * v (Fin.castSucc i) ^ 2) +
    chordJacobiDiag γ z (M + 2 + (k : ℤ)) * v (Fin.last (k + 1)) ^ 2 +
    2 * ((∑ i : Fin k,
      chordJacobiOff γ z (M + 1 + (i : ℕ)) *
        v (Fin.castSucc ⟨i.1, by omega⟩) * v (Fin.castSucc ⟨i.1 + 1, by omega⟩)) +
      chordJacobiOff γ z (M + 1 + (k : ℤ)) * v ⟨k, by omega⟩ * v (Fin.last (k + 1))) =
    (∑ i : Fin (k + 1),
      chordJacobiDiag γ z (M + 1 + (i : ℕ)) * v (Fin.castSucc i) ^ 2) +
    2 * (∑ i : Fin k,
      chordJacobiOff γ z (M + 1 + (i : ℕ)) *
        v (Fin.castSucc ⟨i.1, by omega⟩) * v (Fin.castSucc ⟨i.1 + 1, by omega⟩)) +
    2 * chordJacobiOff γ z (M + 1 + (k : ℤ)) * v ⟨k, by omega⟩ * v (Fin.last (k + 1)) +
    chordJacobiDiag γ z (M + 2 + (k : ℤ)) * v (Fin.last (k + 1)) ^ 2
  ring

/-- Backward discrete Green Riccati slope sequence for the chord-length generating function `L`. -/
noncomputable def chordGreenSlope (γ : Geometry.SupportConvexCurve) : ℕ → ℝ × ℝ → ℝ
  | 0, z => chordL22 γ (Dynamics.billiardMapInv γ.h z)
  | k + 1, z =>
      chordL22 γ (Dynamics.billiardMapInv γ.h z) -
        chordL12 γ (Dynamics.billiardMapInv γ.h z) ^ 2 /
          (chordGreenSlope γ k (Dynamics.billiardMapInv γ.h z) +
            chordL11 γ (Dynamics.billiardMapInv γ.h z))

/-- Base step `k = 0` of `chordGreenSlope`. -/
@[simp]
theorem chordGreenSlope_zero (γ : Geometry.SupportConvexCurve) (z : ℝ × ℝ) :
    chordGreenSlope γ 0 z = chordL22 γ (Dynamics.billiardMapInv γ.h z) :=
  rfl

/-- Recursive step `k + 1` of `chordGreenSlope`. -/
@[simp]
theorem chordGreenSlope_succ (γ : Geometry.SupportConvexCurve) (k : ℕ) (z : ℝ × ℝ) :
    chordGreenSlope γ (k + 1) z =
      chordL22 γ (Dynamics.billiardMapInv γ.h z) -
        chordL12 γ (Dynamics.billiardMapInv γ.h z) ^ 2 /
          (chordGreenSlope γ k (Dynamics.billiardMapInv γ.h z) +
            chordL11 γ (Dynamics.billiardMapInv γ.h z)) :=
  rfl

/-! ### Part 3: Vertical Vectors and Conjugate Points for `{s = const}` -/

/-- Canonical vertical tangent vector `(-ds(0, 1), ds(1, 0))` for the arclength foliation
`{s = const}` at `z`. -/
noncomputable def arclengthVerticalVec (γ : Geometry.SupportConvexCurve) (z : ℝ × ℝ) : ℝ × ℝ :=
  (-fderiv ℝ (arclengthCoord γ) z (0, 1), fderiv ℝ (arclengthCoord γ) z (1, 0))

/-- Definitional unfolding of `arclengthVerticalVec`. -/
theorem arclengthVerticalVec_def (γ : Geometry.SupportConvexCurve) (z : ℝ × ℝ) :
    arclengthVerticalVec γ z =
      (-fderiv ℝ (arclengthCoord γ) z (0, 1), fderiv ℝ (arclengthCoord γ) z (1, 0)) :=
  rfl

/-- Evaluation formula for `arclengthVerticalVec`. -/
@[simp, grind =]
theorem arclengthVerticalVec_apply (γ : Geometry.SupportConvexCurve) (z : ℝ × ℝ) :
    arclengthVerticalVec γ z =
      (-fderiv ℝ (arclengthCoord γ) z (0, 1), fderiv ℝ (arclengthCoord γ) z (1, 0)) :=
  rfl

/-- `arclengthVerticalVec γ z` lies in `ker (ds(z))`. -/
theorem fderiv_arclengthCoord_arclengthVerticalVec (γ : Geometry.SupportConvexCurve)
    (z : ℝ × ℝ) :
    fderiv ℝ (arclengthCoord γ) z (arclengthVerticalVec γ z) = 0 := by
  have hdecomp : arclengthVerticalVec γ z =
      (-fderiv ℝ (arclengthCoord γ) z (0, 1)) • (1, 0) +
        (fderiv ℝ (arclengthCoord γ) z (1, 0)) • (0, 1) := by
    ext <;> simp [arclengthVerticalVec_apply]
  rw [hdecomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

private lemma fderiv_arclengthCoord_fst_ne_zero (γ : Geometry.SupportConvexCurve) {z : ℝ × ℝ}
    (hz : z ∈ Dynamics.billiardPhaseSpace γ.h) :
    fderiv ℝ (arclengthCoord γ) z (1, 0) ≠ 0 := by
  have hds := (hasFDerivAt_arclengthCoord γ hz).2 (1, 0)
  have hf2 := Dynamics.fderiv_billiardMap_snd γ.contDiff_h γ.radiusOfCurvature_pos hz (1, 0)
  dsimp only at hf2 hds
  have hρ_pos : 0 < γ.radiusOfCurvature (Dynamics.angularOfSymplectic γ.h z).1 :=
    γ.radiusOfCurvature_pos _
  have hS12_pos : 0 < Dynamics.billiardS12 γ.h z :=
    Dynamics.billiardS12_pos γ.contDiff_h γ.radiusOfCurvature_pos hz
  rw [hds, hf2]
  have hval : γ.radiusOfCurvature (Dynamics.angularOfSymplectic γ.h z).1 / 2 *
      (0 + -(1 + Dynamics.billiardS11 γ.h z * 0) / Dynamics.billiardS12 γ.h z) =
      -(γ.radiusOfCurvature (Dynamics.angularOfSymplectic γ.h z).1 /
        (2 * Dynamics.billiardS12 γ.h z)) := by ring
  rw [hval]
  exact neg_ne_zero.mpr (div_ne_zero hρ_pos.ne' (mul_ne_zero two_ne_zero hS12_pos.ne'))

/-- `arclengthVerticalVec γ z` is nonzero on `Dynamics.billiardPhaseSpace γ.h`. -/
theorem arclengthVerticalVec_ne_zero (γ : Geometry.SupportConvexCurve) {z : ℝ × ℝ}
    (hz : z ∈ Dynamics.billiardPhaseSpace γ.h) :
    arclengthVerticalVec γ z ≠ 0 := by
  have hds_ne := fderiv_arclengthCoord_fst_ne_zero γ hz
  intro h0
  exact hds_ne (by simpa [arclengthVerticalVec_apply] using congrArg Prod.snd h0)

/-- No-conjugate-points condition on `B` with respect to the vertical foliation `{s = const}`:
for every `z ∈ B`, every nonzero tangent vector `v` with `ds(z)(v) = 0`, and every `n ≥ 1`,
`ds(T^n z)(DT^n(z) v) ≠ 0`. -/
def HasNoArclengthConjugatePoints (γ : Geometry.SupportConvexCurve) (B : Set (ℝ × ℝ)) : Prop :=
  ∀ z ∈ B, ∀ v : ℝ × ℝ, v ≠ 0 →
    fderiv ℝ (arclengthCoord γ) z v = 0 →
    ∀ n : ℕ, 1 ≤ n →
      fderiv ℝ (arclengthCoord γ) ((Dynamics.billiardMap γ.h)^[n] z)
        (fderiv ℝ ((Dynamics.billiardMap γ.h)^[n]) z v) ≠ 0

/-- Definitional unfolding of `HasNoArclengthConjugatePoints`. -/
theorem hasNoArclengthConjugatePoints_def (γ : Geometry.SupportConvexCurve) (B : Set (ℝ × ℝ)) :
    HasNoArclengthConjugatePoints γ B =
      ∀ z ∈ B, ∀ v : ℝ × ℝ, v ≠ 0 →
        fderiv ℝ (arclengthCoord γ) z v = 0 →
        ∀ n : ℕ, 1 ≤ n →
          fderiv ℝ (arclengthCoord γ) ((Dynamics.billiardMap γ.h)^[n] z)
            (fderiv ℝ ((Dynamics.billiardMap γ.h)^[n]) z v) ≠ 0 :=
  rfl

/-- Characterization of `HasNoArclengthConjugatePoints` in terms of `arclengthVerticalVec`. -/
theorem hasNoArclengthConjugatePoints_iff_verticalVec {γ : Geometry.SupportConvexCurve}
    {B : Set (ℝ × ℝ)} (hB : B ⊆ Dynamics.billiardPhaseSpace γ.h) :
    HasNoArclengthConjugatePoints γ B ↔
      ∀ z ∈ B, ∀ n : ℕ, 1 ≤ n →
        fderiv ℝ (arclengthCoord γ) ((Dynamics.billiardMap γ.h)^[n] z)
          (fderiv ℝ ((Dynamics.billiardMap γ.h)^[n]) z (arclengthVerticalVec γ z)) ≠ 0 := by
  refine ⟨fun h z hz n hn ↦
    h z hz (arclengthVerticalVec γ z) (arclengthVerticalVec_ne_zero γ (hB hz))
      (fderiv_arclengthCoord_arclengthVerticalVec γ z) n hn,
    fun h z hz v hv hds n hn ↦ ?_⟩
  have hds1_ne := fderiv_arclengthCoord_fst_ne_zero γ (hB hz)
  have hv_decomp : v = v.1 • (1, 0) + v.2 • (0, 1) := by ext <;> simp
  have hlin : v.1 * fderiv ℝ (arclengthCoord γ) z (1, 0) +
      v.2 * fderiv ℝ (arclengthCoord γ) z (0, 1) = 0 := by
    have h1 := hds
    rw [hv_decomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h1
    exact h1
  set c : ℝ := v.2 / fderiv ℝ (arclengthCoord γ) z (1, 0)
  have hc_ne : c ≠ 0 := by
    intro hc0
    have hv2 : v.2 = 0 := (div_eq_zero_iff.mp hc0).resolve_right hds1_ne
    rw [hv2, zero_mul, add_zero] at hlin
    have hv1 : v.1 = 0 := (mul_eq_zero.mp hlin).resolve_right hds1_ne
    exact hv (Prod.ext hv1 hv2)
  have hv_eq : v = c • arclengthVerticalVec γ z := by
    ext
    · change v.1 = c * -fderiv ℝ (arclengthCoord γ) z (0, 1)
      dsimp only [c]
      field_simp [hds1_ne]
      linarith
    · change v.2 = c * fderiv ℝ (arclengthCoord γ) z (1, 0)
      dsimp only [c]
      exact (div_mul_cancel₀ v.2 hds1_ne).symm
  rw [hv_eq, map_smul, map_smul, smul_eq_mul]
  exact mul_ne_zero hc_ne (h z hz n hn)

end Papers.arxiv_2209_12743
