module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chikun Liao, Feng Wang, Vincent K. N. Lau,
   "Optimized Design for IRS-Assisted Integrated Sensing and Communication Systems in Clutter
   Environments", arXiv:2208.03970 (v1), https://arxiv.org/abs/2208.03970v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2208_03970.SystemModel

import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Type-I Transmit Beamforming SDR and Rank-One Reconstruction (`(P1.1)`)

Semidefinite relaxation `(P1.1)` of the BS transmit beamforming and sensing covariance optimization
subproblem for fixed IRS phase shifts $\boldsymbol{\Phi}$ in the Type-I CU case, convexity,
compactness, and attainment of optimal solutions, rank-one outer-product and EVD equivalences,
rank-one reconstruction (`Lemma 1`), positive-semidefiniteness of the reconstructed sensing
covariance $\tilde{\boldsymbol{R}}_0^{\mathrm{I}*}$, and zero SDR relaxation gap, proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2208_03970.sdpTotalCov`, `Papers.arxiv_2208_03970.sdpCrossCorrComplex`,
  `Papers.arxiv_2208_03970.sdpCrossCorrRe`, and
  `Papers.arxiv_2208_03970.sdpMinBeampatternGain`: matrix-level total covariance
  $\boldsymbol{R}_0 + \sum_{k=1}^K \boldsymbol{W}_k$, cross-correlation, and minimum target
  beampattern gain.
- `Papers.arxiv_2208_03970.FeasibleTypeISdr`,
  `Papers.arxiv_2208_03970.FeasibleTypeIRankOneSdr`,
  `Papers.arxiv_2208_03970.convex_feasibleTypeISdr`,
  `Papers.arxiv_2208_03970.isCompact_feasibleTypeISdr`, and
  `Papers.arxiv_2208_03970.exists_optimal_feasibleTypeISdr`: relaxed and rank-one constrained
  formulations of subproblem `(P1.1)`, convexity, compactness, and attainment of the optimum.
- `Papers.arxiv_2208_03970.feasibleTypeI_iff_feasibleTypeIRankOneSdr` and
  `Papers.arxiv_2208_03970.exists_eigen_beamformer_of_feasibleTypeIRankOneSdr`: equivalence
  between `(P1)` under fixed $\boldsymbol{\Phi}$ and rank-one `(P1.1)`, plus EVD rank-one
  extraction.
- `Papers.arxiv_2208_03970.reconstructBeamformer`,
  `Papers.arxiv_2208_03970.reconstructSensingCov`,
  `Papers.arxiv_2208_03970.posSemidef_reconstructSensingCov`,
  `Papers.arxiv_2208_03970.feasibleTypeI_reconstruct_of_feasibleTypeISdr`,
  `Papers.arxiv_2208_03970.lemma1_rankOne_reconstruction`,
  `Papers.arxiv_2208_03970.optValTypeISdr_eq_optValTypeIFixedPhase`, and
  `Papers.arxiv_2208_03970.exists_optimal_feasibleTypeIFixedPhase`: rank-one reconstruction,
  optimality for `(P1)` under fixed $\boldsymbol{\Phi}$, tightness of the SDR relaxation, and
  unconditional attainment of an optimal `(P1)` beamformer design under fixed phases.

## Source correspondence

- `arXiv:2208.03970v1`, Section III.A (`main.tex`, eq. (12), lines 194–208): `FeasibleTypeISdr`,
  `FeasibleTypeIRankOneSdr`, `convex_feasibleTypeISdr`, `exists_optimal_feasibleTypeISdr`,
  `feasibleTypeI_iff_feasibleTypeIRankOneSdr`,
  `exists_eigen_beamformer_of_feasibleTypeIRankOneSdr`.
- `arXiv:2208.03970v1`, Section III.A (`Lemma 1`, eq. (13), lines 209–220) & Appendix A
  (`main.tex`, eqs. (31)–(34), lines 482–511): `reconstructBeamformer`, `reconstructSensingCov`,
  `posSemidef_reconstructSensingCov`, `feasibleTypeI_reconstruct_of_feasibleTypeISdr`,
  `lemma1_rankOne_reconstruction`, `optValTypeISdr_eq_optValTypeIFixedPhase`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` (Item 2) regarding the Hermitianized
real-part cross-correlation constraint `sdpCrossCorrRe`.
-/

@[expose] public section

namespace Papers.arxiv_2208_03970

open scoped ComplexConjugate ComplexOrder Matrix

/-! ### Matrix-Variable Covariance, Trace Identities, and Performance Metrics -/

/-- Total BS transmit covariance $\boldsymbol{R}_0 + \sum_{k=1}^K \boldsymbol{W}_k$ in terms of
matrix beamforming variables $\{\boldsymbol{W}_k\}_{k=1}^K$. -/
def sdpTotalCov {M K : ℕ} (R0 : Matrix (Fin M) (Fin M) ℂ)
    (W : Fin K → Matrix (Fin M) (Fin M) ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  R0 + ∑ k : Fin K, W k

lemma sdpTotalCov_def {M K : ℕ} (R0 : Matrix (Fin M) (Fin M) ℂ)
    (W : Fin K → Matrix (Fin M) (Fin M) ℂ) :
    sdpTotalCov R0 W = R0 + ∑ k : Fin K, W k := rfl

@[simp]
lemma sdpTotalCov_vecMulVec {M K : ℕ} (R0 : Matrix (Fin M) (Fin M) ℂ)
    (w : Fin K → Fin M → ℂ) :
    sdpTotalCov R0 (fun k ↦ Matrix.vecMulVec (w k) (star (w k))) = totalCov R0 w := rfl

/-- Real-linearity of `sdpTotalCov` in `(R0, W)`. -/
theorem sdpTotalCov_real_combo {M K : ℕ} (a b : ℝ)
    (W₁ W₂ : Fin K → Matrix (Fin M) (Fin M) ℂ) (R₁ R₂ : Matrix (Fin M) (Fin M) ℂ) :
    sdpTotalCov (a • R₁ + b • R₂) (fun k ↦ a • W₁ k + b • W₂ k) =
      a • sdpTotalCov R₁ W₁ + b • sdpTotalCov R₂ W₂ := by
  ext i j
  simp only [sdpTotalCov_def, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
    Complex.real_smul, Finset.sum_add_distrib]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  ring

/-- Total matrix covariance $\boldsymbol{R}_0 + \sum_{k=1}^K \boldsymbol{W}_k$ is positive
semidefinite whenever $\boldsymbol{R}_0 \succeq \boldsymbol{0}$ and $\boldsymbol{W}_k \succeq
\boldsymbol{0}$ for all $k$. -/
theorem posSemidef_sdpTotalCov {M K : ℕ} {R0 : Matrix (Fin M) (Fin M) ℂ}
    (hR0 : R0.PosSemidef) {W : Fin K → Matrix (Fin M) (Fin M) ℂ}
    (hW : ∀ k : Fin K, (W k).PosSemidef) : (sdpTotalCov R0 W).PosSemidef := by
  rw [sdpTotalCov_def]
  exact hR0.add (Matrix.posSemidef_sum Finset.univ fun k _ ↦ hW k)

/-- Real trace identity $\mathrm{Re}(\mathrm{tr}((\boldsymbol{h}\boldsymbol{h}^H)\boldsymbol{W})) =
\mathrm{Re}(\boldsymbol{h}^H \boldsymbol{W} \boldsymbol{h})$. -/
theorem trace_vecMulVec_mul_re {M : ℕ} (h : Fin M → ℂ) (W : Matrix (Fin M) (Fin M) ℂ) :
    (Matrix.vecMulVec h (star h) * W).trace.re = quadFormRe W h := by
  rw [trace_vecMulVec_mul, quadFormRe_def]

/-- Matrix-variable complex upper-triangular target cross-correlation pattern sum. -/
noncomputable def sdpCrossCorrComplex {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (R0 : Matrix (Fin M) (Fin M) ℂ)
    (W : Fin K → Matrix (Fin M) (Fin M) ℂ) : ℂ :=
  (2 : ℂ) / ((L : ℂ) * ((L : ℂ) - 1)) *
    ∑ l : Fin L, ∑ i ∈ Finset.univ.filter (fun i : Fin L ↦ l < i),
      bilinearForm (sdpTotalCov R0 W)
        (effectiveTargetChannel ch Φ l) (effectiveTargetChannel ch Φ i)

lemma sdpCrossCorrComplex_def {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (R0 : Matrix (Fin M) (Fin M) ℂ)
    (W : Fin K → Matrix (Fin M) (Fin M) ℂ) :
    sdpCrossCorrComplex ch Φ R0 W =
      (2 : ℂ) / ((L : ℂ) * ((L : ℂ) - 1)) *
        ∑ l : Fin L, ∑ i ∈ Finset.univ.filter (fun i : Fin L ↦ l < i),
          bilinearForm (sdpTotalCov R0 W)
            (effectiveTargetChannel ch Φ l) (effectiveTargetChannel ch Φ i) := rfl

@[simp]
lemma sdpCrossCorrComplex_vecMulVec {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (R0 : Matrix (Fin M) (Fin M) ℂ)
    (w : Fin K → Fin M → ℂ) :
    sdpCrossCorrComplex ch Φ R0 (fun k ↦ Matrix.vecMulVec (w k) (star (w k))) =
      crossCorrComplex ch Φ R0 w := rfl

/-- Real part of the matrix-variable target cross-correlation pattern sum. -/
noncomputable def sdpCrossCorrRe {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (R0 : Matrix (Fin M) (Fin M) ℂ)
    (W : Fin K → Matrix (Fin M) (Fin M) ℂ) : ℝ :=
  (sdpCrossCorrComplex ch Φ R0 W).re

lemma sdpCrossCorrRe_def {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (R0 : Matrix (Fin M) (Fin M) ℂ)
    (W : Fin K → Matrix (Fin M) (Fin M) ℂ) :
    sdpCrossCorrRe ch Φ R0 W = (sdpCrossCorrComplex ch Φ R0 W).re := rfl

@[simp]
lemma sdpCrossCorrRe_vecMulVec {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (R0 : Matrix (Fin M) (Fin M) ℂ)
    (w : Fin K → Fin M → ℂ) :
    sdpCrossCorrRe ch Φ R0 (fun k ↦ Matrix.vecMulVec (w k) (star (w k))) =
      crossCorrRe ch Φ R0 w := rfl

/-- Real-linearity of `sdpCrossCorrRe` in `(W, R0)`. -/
theorem sdpCrossCorrRe_combo {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (a b : ℝ)
    (W₁ W₂ : Fin K → Matrix (Fin M) (Fin M) ℂ) (R₁ R₂ : Matrix (Fin M) (Fin M) ℂ) :
    sdpCrossCorrRe ch Φ (a • R₁ + b • R₂) (fun k ↦ a • W₁ k + b • W₂ k) =
      a * sdpCrossCorrRe ch Φ R₁ W₁ + b * sdpCrossCorrRe ch Φ R₂ W₂ := by
  have hcov : sdpTotalCov (a • R₁ + b • R₂) (fun k ↦ a • W₁ k + b • W₂ k) =
      (a : ℂ) • sdpTotalCov R₁ W₁ + (b : ℂ) • sdpTotalCov R₂ W₂ := by
    rw [sdpTotalCov_real_combo]
    ext i j
    simp [Complex.real_smul]
  simp only [sdpCrossCorrRe_def, sdpCrossCorrComplex_def, hcov, bilinearForm_add_matrix,
    bilinearForm_smul_matrix, Finset.sum_add_distrib, ← Finset.mul_sum]
  set c : ℂ := (2 : ℂ) / ((L : ℂ) * ((L : ℂ) - 1))
  set S₁ : ℂ := ∑ x : Fin L, ∑ i ∈ Finset.univ.filter (fun i ↦ x < i),
    bilinearForm (sdpTotalCov R₁ W₁) (effectiveTargetChannel ch Φ x) (effectiveTargetChannel ch Φ i)
  set S₂ : ℂ := ∑ x : Fin L, ∑ i ∈ Finset.univ.filter (fun i ↦ x < i),
    bilinearForm (sdpTotalCov R₂ W₂) (effectiveTargetChannel ch Φ x) (effectiveTargetChannel ch Φ i)
  have hmul : c * ((a : ℂ) * S₁ + (b : ℂ) * S₂) = (a : ℂ) * (c * S₁) + (b : ℂ) * (c * S₂) := by
    ring
  rw [hmul, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]

/-- Minimum target sensing beampattern gain for matrix-variable transmission design `(W, R0)`. -/
noncomputable def sdpMinBeampatternGain {M N K Q L : ℕ} (hL : 0 < L)
    (ch : IrsIsacChannel M N K Q L) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (R0 : Matrix (Fin M) (Fin M) ℂ) (W : Fin K → Matrix (Fin M) (Fin M) ℂ) : ℝ :=
  Finset.univ.inf' ⟨⟨0, hL⟩, Finset.mem_univ _⟩
    (fun l ↦ quadFormRe (sdpTotalCov R0 W) (effectiveTargetChannel ch Φ l))

lemma sdpMinBeampatternGain_def {M N K Q L : ℕ} (hL : 0 < L)
    (ch : IrsIsacChannel M N K Q L) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (R0 : Matrix (Fin M) (Fin M) ℂ) (W : Fin K → Matrix (Fin M) (Fin M) ℂ) :
    sdpMinBeampatternGain hL ch Φ R0 W =
      Finset.univ.inf' ⟨⟨0, hL⟩, Finset.mem_univ _⟩
        (fun l ↦ quadFormRe (sdpTotalCov R0 W) (effectiveTargetChannel ch Φ l)) := rfl

@[simp]
lemma sdpMinBeampatternGain_vecMulVec {M N K Q L : ℕ} (hL : 0 < L)
    (ch : IrsIsacChannel M N K Q L) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (R0 : Matrix (Fin M) (Fin M) ℂ) (w : Fin K → Fin M → ℂ) :
    sdpMinBeampatternGain hL ch Φ R0 (fun k ↦ Matrix.vecMulVec (w k) (star (w k))) =
      minBeampatternGain hL ch Φ R0 w := rfl

/-- Exact characterization of lower bounds on `sdpMinBeampatternGain`. -/
@[simp]
theorem le_sdpMinBeampatternGain_iff {M N K Q L : ℕ} (hL : 0 < L)
    (ch : IrsIsacChannel M N K Q L) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (R0 : Matrix (Fin M) (Fin M) ℂ) (W : Fin K → Matrix (Fin M) (Fin M) ℂ) (t : ℝ) :
    t ≤ sdpMinBeampatternGain hL ch Φ R0 W ↔
      ∀ l : Fin L, t ≤ quadFormRe (sdpTotalCov R0 W) (effectiveTargetChannel ch Φ l) := by
  rw [sdpMinBeampatternGain_def, @Finset.le_inf'_iff _ _ _ _ ⟨⟨0, hL⟩, Finset.mem_univ _⟩]
  simp

/-- Superadditivity (concavity) of `sdpMinBeampatternGain` under nonnegative linear combinations. -/
theorem sdpMinBeampatternGain_combo_ge {M N K Q L : ℕ} (hL : 0 < L)
    (ch : IrsIsacChannel M N K Q L) (Φ : Matrix (Fin N) (Fin N) ℂ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (W₁ W₂ : Fin K → Matrix (Fin M) (Fin M) ℂ) (R₁ R₂ : Matrix (Fin M) (Fin M) ℂ) :
    a * sdpMinBeampatternGain hL ch Φ R₁ W₁ + b * sdpMinBeampatternGain hL ch Φ R₂ W₂ ≤
      sdpMinBeampatternGain hL ch Φ (a • R₁ + b • R₂) (fun k ↦ a • W₁ k + b • W₂ k) := by
  rw [le_sdpMinBeampatternGain_iff]
  intro l
  have h1 : sdpMinBeampatternGain hL ch Φ R₁ W₁ ≤
      quadFormRe (sdpTotalCov R₁ W₁) (effectiveTargetChannel ch Φ l) :=
    (le_sdpMinBeampatternGain_iff hL ch Φ R₁ W₁ _).mp le_rfl l
  have h2 : sdpMinBeampatternGain hL ch Φ R₂ W₂ ≤
      quadFormRe (sdpTotalCov R₂ W₂) (effectiveTargetChannel ch Φ l) :=
    (le_sdpMinBeampatternGain_iff hL ch Φ R₂ W₂ _).mp le_rfl l
  rw [sdpTotalCov_real_combo, quadFormRe_add_matrix, quadFormRe_realSmul_matrix,
    quadFormRe_realSmul_matrix]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)

private lemma continuous_finset_inf' {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) (hs : s.Nonempty) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.inf' hs (fun i ↦ f i x)) := by
  classical
  induction s using Finset.cons_induction with
  | empty => exact False.elim (Finset.not_nonempty_empty hs)
  | cons a t hat ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simp only [Finset.cons_empty, Finset.inf'_singleton]
      exact hf a (Finset.mem_singleton_self a)
    · have hEq : (fun x ↦ (Finset.cons a t hat).inf' hs (fun i ↦ f i x)) =
          fun x ↦ min (f a x) (t.inf' ht (fun i ↦ f i x)) := by
        ext x
        exact Finset.inf'_cons ht (fun i ↦ f i x)
      rw [hEq]
      exact (hf a (Finset.mem_cons_self a t)).min
        (ih ht fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

/-- Continuity of `sdpMinBeampatternGain` in the matrix design pair `(W, R0)`. -/
theorem continuous_sdpMinBeampatternGain {M N K Q L : ℕ} (hL : 0 < L)
    (ch : IrsIsacChannel M N K Q L) (Φ : Matrix (Fin N) (Fin N) ℂ) :
    Continuous (fun p : (Fin K → Matrix (Fin M) (Fin M) ℂ) × Matrix (Fin M) (Fin M) ℂ ↦
      sdpMinBeampatternGain hL ch Φ p.2 p.1) := by
  refine continuous_finset_inf' Finset.univ ⟨⟨0, hL⟩, Finset.mem_univ _⟩ fun l _ ↦
    (continuous_quadFormRe (effectiveTargetChannel ch Φ l)).comp
      (by simp only [sdpTotalCov_def]; fun_prop)

/-! ### Subproblem `(P1.1)`: Convexity, Compactness, Attainment, and Rank-One Equivalence -/

/-- Feasibility predicate for the SDR-relaxed Type-I BS transmission subproblem. -/
def FeasibleTypeISdr {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (W : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (R0 : Matrix (Fin M) (Fin M) ℂ) : Prop :=
  R0.PosSemidef ∧
  (∀ k : Fin K, (W k).PosSemidef) ∧
  R0.trace.re + ∑ k : Fin K, (W k).trace.re ≤ ch.maxPower ∧
  (∀ k : Fin K, 0 ≤ (1 / ch.sinrThresh k) * quadFormRe (W k) (effectiveCuChannel ch Φ k) -
    ∑ j ∈ Finset.univ.erase k, quadFormRe (W j) (effectiveCuChannel ch Φ k) -
    ch.noiseVar k) ∧
  (∀ q : Fin Q, quadFormRe (sdpTotalCov R0 W) (effectiveClutterChannel ch Φ q) ≤
    ch.clutterThresh q) ∧
  sdpCrossCorrRe ch Φ R0 W ≤ ch.crossThresh

@[simp, grind =]
theorem FeasibleTypeISdr_iff {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (W : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (R0 : Matrix (Fin M) (Fin M) ℂ) :
    FeasibleTypeISdr ch Φ W R0 ↔
      R0.PosSemidef ∧
      (∀ k : Fin K, (W k).PosSemidef) ∧
      R0.trace.re + ∑ k : Fin K, (W k).trace.re ≤ ch.maxPower ∧
      (∀ k : Fin K, 0 ≤ (1 / ch.sinrThresh k) * quadFormRe (W k) (effectiveCuChannel ch Φ k) -
        ∑ j ∈ Finset.univ.erase k, quadFormRe (W j) (effectiveCuChannel ch Φ k) -
        ch.noiseVar k) ∧
      (∀ q : Fin Q, quadFormRe (sdpTotalCov R0 W) (effectiveClutterChannel ch Φ q) ≤
        ch.clutterThresh q) ∧
      sdpCrossCorrRe ch Φ R0 W ≤ ch.crossThresh := Iff.rfl

/-- Feasibility predicate for the rank-one constrained Type-I BS transmission subproblem. -/
def FeasibleTypeIRankOneSdr {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (W : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (R0 : Matrix (Fin M) (Fin M) ℂ) : Prop :=
  FeasibleTypeISdr ch Φ W R0 ∧ ∀ k : Fin K, (W k).rank ≤ 1

@[simp, grind =]
theorem FeasibleTypeIRankOneSdr_iff {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (W : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (R0 : Matrix (Fin M) (Fin M) ℂ) :
    FeasibleTypeIRankOneSdr ch Φ W R0 ↔
      FeasibleTypeISdr ch Φ W R0 ∧ ∀ k : Fin K, (W k).rank ≤ 1 := Iff.rfl

/-- Convexity of the SDR-relaxed Type-I feasible set over `ℝ`. -/
theorem convex_feasibleTypeISdr {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (Φ : Matrix (Fin N) (Fin N) ℂ) :
    Convex ℝ {p : (Fin K → Matrix (Fin M) (Fin M) ℂ) × Matrix (Fin M) (Fin M) ℂ |
      FeasibleTypeISdr ch Φ p.1 p.2} := by
  rintro ⟨W₁, R₁⟩ ⟨hR₁, hW₁, hpow₁, hsinr₁, hclut₁, hcross₁⟩
    ⟨W₂, R₂⟩ ⟨hR₂, hW₂, hpow₂, hsinr₂, hclut₂, hcross₂⟩ a b ha hb hab
  change FeasibleTypeISdr ch Φ (fun k ↦ a • W₁ k + b • W₂ k) (a • R₁ + b • R₂)
  refine ⟨(hR₁.smul ha).add (hR₂.smul hb),
    fun k ↦ ((hW₁ k).smul ha).add ((hW₂ k).smul hb), ?_, fun k ↦ ?_, fun q ↦ ?_, ?_⟩
  · simp only [Matrix.trace_add, Matrix.trace_smul, Complex.add_re, Complex.real_smul,
      Complex.re_ofReal_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    calc a * R₁.trace.re + b * R₂.trace.re +
          (a * ∑ k, (W₁ k).trace.re + b * ∑ k, (W₂ k).trace.re)
        = a * (R₁.trace.re + ∑ k, (W₁ k).trace.re) +
            b * (R₂.trace.re + ∑ k, (W₂ k).trace.re) := by ring
      _ ≤ a * ch.maxPower + b * ch.maxPower :=
          add_le_add (mul_le_mul_of_nonneg_left hpow₁ ha) (mul_le_mul_of_nonneg_left hpow₂ hb)
      _ = ch.maxPower := by rw [← add_mul, hab, one_mul]
  · simp only [quadFormRe_add_matrix, quadFormRe_realSmul_matrix,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    have hk₁ := mul_nonneg ha (hsinr₁ k)
    have hk₂ := mul_nonneg hb (hsinr₂ k)
    have hnoise_ab : a * ch.noiseVar k + b * ch.noiseVar k = ch.noiseVar k := by
      rw [← add_mul, hab, one_mul]
    linarith
  · rw [sdpTotalCov_real_combo, quadFormRe_add_matrix, quadFormRe_realSmul_matrix,
      quadFormRe_realSmul_matrix]
    calc a * quadFormRe (sdpTotalCov R₁ W₁) (effectiveClutterChannel ch Φ q) +
          b * quadFormRe (sdpTotalCov R₂ W₂) (effectiveClutterChannel ch Φ q)
        ≤ a * ch.clutterThresh q + b * ch.clutterThresh q :=
          add_le_add (mul_le_mul_of_nonneg_left (hclut₁ q) ha)
            (mul_le_mul_of_nonneg_left (hclut₂ q) hb)
      _ = ch.clutterThresh q := by rw [← add_mul, hab, one_mul]
  · rw [sdpCrossCorrRe_combo]
    calc a * sdpCrossCorrRe ch Φ R₁ W₁ + b * sdpCrossCorrRe ch Φ R₂ W₂
        ≤ a * ch.crossThresh + b * ch.crossThresh :=
          add_le_add (mul_le_mul_of_nonneg_left hcross₁ ha) (mul_le_mul_of_nonneg_left hcross₂ hb)
      _ = ch.crossThresh := by rw [← add_mul, hab, one_mul]

/-- Continuity of `sdpTotalCov p.2 p.1` on the product space of beamforming and sensing matrices. -/
theorem continuous_sdpTotalCov_pair (M K : ℕ) :
    Continuous (fun p : (Fin K → Matrix (Fin M) (Fin M) ℂ) × Matrix (Fin M) (Fin M) ℂ ↦
      sdpTotalCov p.2 p.1) := by
  simp only [sdpTotalCov_def]
  fun_prop

/-- Continuity of `sdpCrossCorrRe` on the product space of beamforming and sensing matrices. -/
theorem continuous_sdpCrossCorrRe_pair {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (Φ : Matrix (Fin N) (Fin N) ℂ) :
    Continuous (fun p : (Fin K → Matrix (Fin M) (Fin M) ℂ) × Matrix (Fin M) (Fin M) ℂ ↦
      sdpCrossCorrRe ch Φ p.2 p.1) := by
  simp only [sdpCrossCorrRe_def, sdpCrossCorrComplex_def]
  have hb : ∀ l i : Fin L, Continuous
      (fun p : (Fin K → Matrix (Fin M) (Fin M) ℂ) × Matrix (Fin M) (Fin M) ℂ ↦
        bilinearForm (sdpTotalCov p.2 p.1)
          (effectiveTargetChannel ch Φ l) (effectiveTargetChannel ch Φ i)) := fun l i ↦
    (continuous_bilinearForm _ _).comp (continuous_sdpTotalCov_pair M K)
  fun_prop

/-- Continuity of the matrix-sum real trace `p.2.trace.re + ∑ k, (p.1 k).trace.re`. -/
theorem continuous_sdpPowerTrace_pair (M K : ℕ) :
    Continuous (fun p : (Fin K → Matrix (Fin M) (Fin M) ℂ) × Matrix (Fin M) (Fin M) ℂ ↦
      p.2.trace.re + ∑ k : Fin K, (p.1 k).trace.re) := by
  simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
  fun_prop

/-- Closedness of the SDR-relaxed Type-I feasible set. -/
theorem isClosed_feasibleTypeISdr {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (Φ : Matrix (Fin N) (Fin N) ℂ) :
    IsClosed {p : (Fin K → Matrix (Fin M) (Fin M) ℂ) × Matrix (Fin M) (Fin M) ℂ |
      FeasibleTypeISdr ch Φ p.1 p.2} := by
  have hc1 : IsClosed
      {p : (Fin K → Matrix (Fin M) (Fin M) ℂ) × Matrix (Fin M) (Fin M) ℂ | p.2.PosSemidef} :=
    (isClosed_posSemidef M).preimage continuous_snd
  have hc2 : IsClosed
      {p : (Fin K → Matrix (Fin M) (Fin M) ℂ) × Matrix (Fin M) (Fin M) ℂ |
        ∀ k : Fin K, (p.1 k).PosSemidef} := by
    simp_rw [Set.ofPred_forall]
    exact isClosed_iInter fun k ↦ (isClosed_posSemidef M).preimage (show Continuous
      (fun p : (Fin K → Matrix (Fin M) (Fin M) ℂ) × Matrix (Fin M) (Fin M) ℂ ↦ p.1 k) by fun_prop)
  have hc3 : IsClosed
      {p : (Fin K → Matrix (Fin M) (Fin M) ℂ) × Matrix (Fin M) (Fin M) ℂ |
        p.2.trace.re + ∑ k : Fin K, (p.1 k).trace.re ≤ ch.maxPower} :=
    isClosed_le (continuous_sdpPowerTrace_pair M K) (continuous_const (y := ch.maxPower))
  have hc4 : IsClosed
      {p : (Fin K → Matrix (Fin M) (Fin M) ℂ) × Matrix (Fin M) (Fin M) ℂ | ∀ k : Fin K,
        0 ≤ (1 / ch.sinrThresh k) * quadFormRe (p.1 k) (effectiveCuChannel ch Φ k) -
          ∑ j ∈ Finset.univ.erase k, quadFormRe (p.1 j) (effectiveCuChannel ch Φ k) -
          ch.noiseVar k} := by
    simp_rw [Set.ofPred_forall]
    refine isClosed_iInter fun k ↦ isClosed_le (continuous_const (y := (0 : ℝ))) ?_
    fun_prop
  have hc5 : IsClosed {p : (Fin K → Matrix (Fin M) (Fin M) ℂ) × Matrix (Fin M) (Fin M) ℂ |
      ∀ q : Fin Q, quadFormRe (sdpTotalCov p.2 p.1) (effectiveClutterChannel ch Φ q) ≤
        ch.clutterThresh q} := by
    simp_rw [Set.ofPred_forall]
    exact isClosed_iInter fun q ↦ isClosed_le
      ((continuous_quadFormRe _).comp (continuous_sdpTotalCov_pair M K))
      (continuous_const (y := ch.clutterThresh q))
  have hc6 : IsClosed {p : (Fin K → Matrix (Fin M) (Fin M) ℂ) × Matrix (Fin M) (Fin M) ℂ |
      sdpCrossCorrRe ch Φ p.2 p.1 ≤ ch.crossThresh} :=
    isClosed_le (continuous_sdpCrossCorrRe_pair ch Φ) (continuous_const (y := ch.crossThresh))
  simp only [FeasibleTypeISdr_iff, Set.ofPred_and]
  exact hc1.inter (hc2.inter (hc3.inter (hc4.inter (hc5.inter hc6))))

/-- Compactness of the SDR-relaxed Type-I feasible set. -/
theorem isCompact_feasibleTypeISdr {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (Φ : Matrix (Fin N) (Fin N) ℂ) :
    IsCompact {p : (Fin K → Matrix (Fin M) (Fin M) ℂ) × Matrix (Fin M) (Fin M) ℂ |
      FeasibleTypeISdr ch Φ p.1 p.2} := by
  have hbox : IsCompact ((Set.univ.pi fun _ : Fin K ↦
      {A : Matrix (Fin M) (Fin M) ℂ | A.PosSemidef ∧ A.trace.re ≤ ch.maxPower}) ×ˢ
      {A : Matrix (Fin M) (Fin M) ℂ | A.PosSemidef ∧ A.trace.re ≤ ch.maxPower}) :=
    (isCompact_univ_pi fun _ ↦ isCompact_posSemidef_trace_le M ch.maxPower).prod
      (isCompact_posSemidef_trace_le M ch.maxPower)
  refine hbox.of_isClosed_subset (isClosed_feasibleTypeISdr ch Φ) ?_
  rintro ⟨W, R0⟩ ⟨hR0, hW, hpow, -⟩
  have hR0_nn : 0 ≤ R0.trace.re := (RCLike.nonneg_iff.mp hR0.trace_nonneg).1
  have hW_nn : ∀ k : Fin K, 0 ≤ (W k).trace.re := fun k ↦
    (RCLike.nonneg_iff.mp (hW k).trace_nonneg).1
  have hsum_nn : 0 ≤ ∑ k : Fin K, (W k).trace.re := Finset.sum_nonneg fun k _ ↦ hW_nn k
  refine ⟨fun k _ ↦ ⟨hW k, ?_⟩, ⟨hR0, by linarith⟩⟩
  have hle := Finset.single_le_sum (fun j _ ↦ hW_nn j) (Finset.mem_univ k)
  linarith

/-- Whenever the SDR-relaxed Type-I subproblem is feasible, it attains a global maximum. -/
theorem exists_optimal_feasibleTypeISdr {M N K Q L : ℕ} (hL : 0 < L)
    (ch : IrsIsacChannel M N K Q L) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (hfeas : ∃ W R0, FeasibleTypeISdr ch Φ W R0) :
    ∃ (W : Fin K → Matrix (Fin M) (Fin M) ℂ) (R0 : Matrix (Fin M) (Fin M) ℂ),
      FeasibleTypeISdr ch Φ W R0 ∧
      ∀ W' R0', FeasibleTypeISdr ch Φ W' R0' →
        sdpMinBeampatternGain hL ch Φ R0' W' ≤ sdpMinBeampatternGain hL ch Φ R0 W := by
  rcases hfeas with ⟨W₀, R0₀, h0⟩
  obtain ⟨⟨W, R0⟩, hmem, hmax⟩ := (isCompact_feasibleTypeISdr ch Φ).exists_isMaxOn
    ⟨(W₀, R0₀), h0⟩ (continuous_sdpMinBeampatternGain hL ch Φ).continuousOn
  exact ⟨W, R0, hmem, fun W' R0' h' ↦ @hmax (W', R0') h'⟩

/-- Exact equivalence between Type-I feasibility under fixed phase shifts
$\boldsymbol{\Phi} = \mathrm{diag}(e^{j\phi_1}, \dots, e^{j\phi_N})$ and rank-one SDR feasibility
via $\boldsymbol{W}_k = \boldsymbol{w}_k \boldsymbol{w}_k^H$. -/
theorem feasibleTypeI_iff_feasibleTypeIRankOneSdr {M N K Q L : ℕ}
    {ch : IrsIsacChannel M N K Q L} (hnoise : ∀ k : Fin K, 0 < ch.noiseVar k)
    (hgamma : ∀ k : Fin K, 0 < ch.sinrThresh k)
    (w : Fin K → Fin M → ℂ) (R0 : Matrix (Fin M) (Fin M) ℂ) (φ : Fin N → ℝ) :
    FeasibleTypeI ch w R0 φ ↔
      FeasibleTypeIRankOneSdr ch (phaseMatrix φ)
        (fun k ↦ Matrix.vecMulVec (w k) (star (w k))) R0 := by
  rw [FeasibleTypeI_iff, FeasibleTypeIRankOneSdr_iff, FeasibleTypeISdr_iff]
  simp only [transmitPower_def, trace_vecMulVec_self, Complex.ofReal_re, sdpTotalCov_vecMulVec,
    clutterPower_def, sdpCrossCorrRe_vecMulVec]
  constructor
  · rintro ⟨hR0, hpow, hsinr, hclut, hcross⟩
    refine ⟨⟨hR0, fun k ↦ Matrix.posSemidef_vecMulVec_self_star (w k), hpow,
      fun k ↦ (sinrTypeI_ge_iff (hnoise k) (hgamma k) (phaseMatrix φ) w).mp (hsinr k),
      hclut, hcross⟩, fun k ↦ rank_vecMulVec_le_one (w k)⟩
  · rintro ⟨⟨hR0, _, hpow, hsinr, hclut, hcross⟩, _⟩
    exact ⟨hR0, hpow,
      fun k ↦ (sinrTypeI_ge_iff (hnoise k) (hgamma k) (phaseMatrix φ) w).mpr (hsinr k),
      hclut, hcross⟩

/-- Any feasible solution `(W, R0)` to the rank-one Type-I matrix subproblem factors into
beamformers `W k = w k (w k)ᴴ` that are feasible at `φ`. -/
theorem exists_vecMulVec_of_feasibleTypeIRankOneSdr {M N K Q L : ℕ}
    {ch : IrsIsacChannel M N K Q L} (hnoise : ∀ k : Fin K, 0 < ch.noiseVar k)
    (hgamma : ∀ k : Fin K, 0 < ch.sinrThresh k)
    {W : Fin K → Matrix (Fin M) (Fin M) ℂ} {R0 : Matrix (Fin M) (Fin M) ℂ} {φ : Fin N → ℝ}
    (h : FeasibleTypeIRankOneSdr ch (phaseMatrix φ) W R0) :
    ∃ w : Fin K → Fin M → ℂ,
      (∀ k : Fin K, W k = Matrix.vecMulVec (w k) (star (w k))) ∧
      FeasibleTypeI ch w R0 φ := by
  have hfact : ∀ k : Fin K, ∃ wk : Fin M → ℂ, W k = Matrix.vecMulVec wk (star wk) :=
    fun k ↦ exists_vecMulVec_of_posSemidef_rank_le_one (h.1.2.1 k) (h.2 k)
  choose w hw using hfact
  have hW_eq : W = fun k ↦ Matrix.vecMulVec (w k) (star (w k)) := funext hw
  refine ⟨w, hw, (feasibleTypeI_iff_feasibleTypeIRankOneSdr hnoise hgamma w R0 φ).mpr ?_⟩
  rwa [← hW_eq]

/-- Strict positivity of $\mathrm{Re}(\boldsymbol{h}_{\mathrm{CU},k}^H \boldsymbol{W}_k
\boldsymbol{h}_{\mathrm{CU},k})$ for any feasible solution to the relaxed Type-I subproblem when
$\sigma_k^2 > 0$ and $\Gamma_k > 0$. -/
theorem quadFormRe_cu_pos_of_feasibleTypeISdr {M N K Q L : ℕ}
    {ch : IrsIsacChannel M N K Q L} {Φ : Matrix (Fin N) (Fin N) ℂ}
    {W : Fin K → Matrix (Fin M) (Fin M) ℂ} {R0 : Matrix (Fin M) (Fin M) ℂ}
    (hfeas : FeasibleTypeISdr ch Φ W R0) {k : Fin K}
    (hnoise : 0 < ch.noiseVar k) (hgamma : 0 < ch.sinrThresh k) :
    0 < quadFormRe (W k) (effectiveCuChannel ch Φ k) := by
  have hW := hfeas.2.1
  have hsinr := hfeas.2.2.2.1 k
  have hinterf : 0 ≤ ∑ j ∈ Finset.univ.erase k, quadFormRe (W j) (effectiveCuChannel ch Φ k) :=
    Finset.sum_nonneg fun j _ ↦ quadFormRe_posSemidef_nonneg (hW j) _
  have hmul : 0 < (1 / ch.sinrThresh k) * quadFormRe (W k) (effectiveCuChannel ch Φ k) := by
    linarith
  exact pos_of_mul_pos_right hmul (one_div_pos.mpr hgamma).le

/-- When every matrix $\boldsymbol{W}_k^{\mathrm{I}*}$ in a feasible solution to the Type-I matrix
subproblem satisfies $\mathrm{rank}(\boldsymbol{W}_k^{\mathrm{I}*}) \le 1$, each
$\boldsymbol{W}_k^{\mathrm{I}*}$ decomposes as $\lambda_k \boldsymbol{v}_k \boldsymbol{v}_k^H$
with maximal eigenvalue $\lambda_k > 0$ and unit-norm eigenvector $\|\boldsymbol{v}_k\| = 1$, and
$\boldsymbol{w}_k = \sqrt{\lambda_k}\boldsymbol{v}_k$ is feasible under $\boldsymbol{\Phi}$. -/
theorem exists_eigen_beamformer_of_feasibleTypeIRankOneSdr {M N K Q L : ℕ} (hM : 0 < M)
    {ch : IrsIsacChannel M N K Q L} (hnoise : ∀ k : Fin K, 0 < ch.noiseVar k)
    (hgamma : ∀ k : Fin K, 0 < ch.sinrThresh k)
    {W : Fin K → Matrix (Fin M) (Fin M) ℂ} {R0 : Matrix (Fin M) (Fin M) ℂ} {φ : Fin N → ℝ}
    (h : FeasibleTypeIRankOneSdr ch (phaseMatrix φ) W R0) :
    ∃ (lam : Fin K → ℝ) (v : Fin K → Fin M → ℂ),
      (∀ k : Fin K, 0 < lam k) ∧
      (∀ k : Fin K, (star (v k) ⬝ᵥ v k).re = 1) ∧
      (∀ k : Fin K, W k = (lam k : ℂ) • Matrix.vecMulVec (v k) (star (v k))) ∧
      (∀ k : Fin K, (W k) *ᵥ v k = (lam k : ℂ) • v k) ∧
      (∀ (k : Fin K) (μ : ℝ) (u : Fin M → ℂ), u ≠ 0 → (W k) *ᵥ u = (μ : ℂ) • u → μ ≤ lam k) ∧
      FeasibleTypeI ch (fun k ↦ ((Real.sqrt (lam k) : ℝ) : ℂ) • v k) R0 φ := by
  have heig : ∀ k : Fin K, ∃ (lk : ℝ) (vk : Fin M → ℂ),
      0 ≤ lk ∧ (star vk ⬝ᵥ vk).re = 1 ∧
      W k = (lk : ℂ) • Matrix.vecMulVec vk (star vk) ∧
      (∀ (μ : ℝ) (u : Fin M → ℂ), u ≠ 0 → (W k) *ᵥ u = (μ : ℂ) • u → μ ≤ lk) ∧
      (W k ≠ 0 → 0 < lk ∧ (W k) *ᵥ vk = (lk : ℂ) • vk) :=
    fun k ↦ exists_eigen_vecMulVec_of_posSemidef_rank_le_one hM (h.1.2.1 k) (h.2 k)
  choose lam v hnonneg hnorm hW_eq hmax hne_spec using heig
  have hW_ne : ∀ k : Fin K, W k ≠ 0 := by
    intro k h0
    have hpos := quadFormRe_cu_pos_of_feasibleTypeISdr h.1 (hnoise k) (hgamma k)
    rw [h0, quadFormRe_zero_matrix] at hpos
    exact lt_irrefl 0 hpos
  have hpos : ∀ k : Fin K, 0 < lam k := fun k ↦ (hne_spec k (hW_ne k)).1
  have heigvec : ∀ k : Fin K, (W k) *ᵥ v k = (lam k : ℂ) • v k :=
    fun k ↦ (hne_spec k (hW_ne k)).2
  have houter : ∀ k : Fin K,
      Matrix.vecMulVec (((Real.sqrt (lam k) : ℝ) : ℂ) • v k)
        (star (((Real.sqrt (lam k) : ℝ) : ℂ) • v k)) = W k := by
    intro k
    rw [hW_eq k]
    ext i j
    simp only [Matrix.vecMulVec_apply, Matrix.smul_apply, Pi.smul_apply, Pi.star_apply,
      star_smul, Complex.star_def, Complex.conj_ofReal, smul_eq_mul]
    have hsq : ((Real.sqrt (lam k) : ℝ) : ℂ) * ((Real.sqrt (lam k) : ℝ) : ℂ) = (lam k : ℂ) := by
      norm_cast
      exact Real.mul_self_sqrt (hnonneg k)
    calc ((Real.sqrt (lam k) : ℝ) : ℂ) * v k i * (((Real.sqrt (lam k) : ℝ) : ℂ) * star (v k j))
        = (((Real.sqrt (lam k) : ℝ) : ℂ) * ((Real.sqrt (lam k) : ℝ) : ℂ)) *
            (v k i * star (v k j)) := by ring
      _ = (lam k : ℂ) * (v k i * star (v k j)) := by rw [hsq]
  refine ⟨lam, v, hpos, hnorm, hW_eq, heigvec, hmax,
    (feasibleTypeI_iff_feasibleTypeIRankOneSdr hnoise hgamma _ R0 φ).mpr ?_⟩
  have hfun : (fun k ↦ Matrix.vecMulVec (((Real.sqrt (lam k) : ℝ) : ℂ) • v k)
      (star (((Real.sqrt (lam k) : ℝ) : ℂ) • v k))) = W := funext houter
  rwa [hfun]

/-! ### Rank-One Reconstruction (`Lemma 1`) & Appendix A -/

/-- Reconstructed rank-one beamforming vector
$\tilde{\boldsymbol{w}}_k^* = (\boldsymbol{h}_{\mathrm{CU},k}^H \boldsymbol{W}_k^*
\boldsymbol{h}_{\mathrm{CU},k})^{-1/2} \boldsymbol{W}_k^* \boldsymbol{h}_{\mathrm{CU},k}$. -/
noncomputable def reconstructBeamformer {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (W : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (k : Fin K) : Fin M → ℂ :=
  (((Real.sqrt (quadFormRe (W k) (effectiveCuChannel ch Φ k)))⁻¹ : ℝ) : ℂ) •
    ((W k) *ᵥ effectiveCuChannel ch Φ k)

lemma reconstructBeamformer_def {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (W : Fin K → Matrix (Fin M) (Fin M) ℂ) (k : Fin K) :
    reconstructBeamformer ch Φ W k =
      (((Real.sqrt (quadFormRe (W k) (effectiveCuChannel ch Φ k)))⁻¹ : ℝ) : ℂ) •
        ((W k) *ᵥ effectiveCuChannel ch Φ k) := rfl

/-- Reconstructed sensing covariance matrix
$\tilde{\boldsymbol{R}}_0^* = \boldsymbol{R}_0^* + \sum_{k=1}^K \boldsymbol{W}_k^* -
\sum_{k=1}^K \tilde{\boldsymbol{w}}_k^* (\tilde{\boldsymbol{w}}_k^*)^H$. -/
noncomputable def reconstructSensingCov {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (W : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (R0 : Matrix (Fin M) (Fin M) ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  R0 + ∑ k : Fin K, W k -
    ∑ k : Fin K, Matrix.vecMulVec (reconstructBeamformer ch Φ W k)
      (star (reconstructBeamformer ch Φ W k))

lemma reconstructSensingCov_def {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (W : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (R0 : Matrix (Fin M) (Fin M) ℂ) :
    reconstructSensingCov ch Φ W R0 =
      R0 + ∑ k : Fin K, W k -
        ∑ k : Fin K, Matrix.vecMulVec (reconstructBeamformer ch Φ W k)
          (star (reconstructBeamformer ch Φ W k)) := rfl

/-- Total BS transmit covariance invariance under rank-one reconstruction:
$\tilde{\boldsymbol{R}}_0^* + \sum_{k=1}^K \tilde{\boldsymbol{w}}_k^*
(\tilde{\boldsymbol{w}}_k^*)^H = \boldsymbol{R}_0^* + \sum_{k=1}^K \boldsymbol{W}_k^*$. -/
@[simp]
theorem totalCov_reconstructSensingCov {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (W : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (R0 : Matrix (Fin M) (Fin M) ℂ) :
    totalCov (reconstructSensingCov ch Φ W R0) (reconstructBeamformer ch Φ W) =
      sdpTotalCov R0 W := by
  rw [totalCov_def, reconstructSensingCov_def, sdpTotalCov_def, sub_add_cancel]

/-- Transmit power is preserved by rank-one reconstruction. -/
theorem transmitPower_reconstructSensingCov {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (W : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (R0 : Matrix (Fin M) (Fin M) ℂ) :
    transmitPower (reconstructSensingCov ch Φ W R0) (reconstructBeamformer ch Φ W) =
      R0.trace.re + ∑ k : Fin K, (W k).trace.re := by
  rw [transmitPower_eq_trace_totalCov, totalCov_reconstructSensingCov, sdpTotalCov_def,
    Matrix.trace_add, Matrix.trace_sum, Complex.add_re, Complex.re_sum]

/-- Whenever $\boldsymbol{R}_0 \succeq \boldsymbol{0}$ and $\boldsymbol{W}_k \succeq \boldsymbol{0}$
for all $k$, the reconstructed sensing covariance $\tilde{\boldsymbol{R}}_0^*$ is positive
semidefinite. -/
theorem posSemidef_reconstructSensingCov {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (Φ : Matrix (Fin N) (Fin N) ℂ) {W : Fin K → Matrix (Fin M) (Fin M) ℂ}
    (hW : ∀ k : Fin K, (W k).PosSemidef) {R0 : Matrix (Fin M) (Fin M) ℂ}
    (hR0 : R0.PosSemidef) :
    (reconstructSensingCov ch Φ W R0).PosSemidef := by
  have heq : reconstructSensingCov ch Φ W R0 =
      R0 + ∑ k : Fin K, (W k - Matrix.vecMulVec (reconstructBeamformer ch Φ W k)
        (star (reconstructBeamformer ch Φ W k))) := by
    rw [reconstructSensingCov_def, Finset.sum_sub_distrib, add_sub_assoc]
  rw [heq]
  exact hR0.add (Matrix.posSemidef_sum Finset.univ fun k _ ↦
    posSemidef_sub_rankOne_of_posSemidef (hW k) (effectiveCuChannel ch Φ k))

/-- Exact desired signal-power preservation at communication user `k` under rank-one
reconstruction. -/
theorem quadFormRe_reconstructBeamformer_eq {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (Φ : Matrix (Fin N) (Fin N) ℂ) {W : Fin K → Matrix (Fin M) (Fin M) ℂ}
    {k : Fin K} (hWk : (W k).PosSemidef) :
    quadFormRe (Matrix.vecMulVec (reconstructBeamformer ch Φ W k)
      (star (reconstructBeamformer ch Φ W k))) (effectiveCuChannel ch Φ k) =
      quadFormRe (W k) (effectiveCuChannel ch Φ k) :=
  quadFormRe_rankOne_projection_eq hWk (effectiveCuChannel ch Φ k)

/-- Multi-user interference non-increase at communication user `k` from any other user `j` under
rank-one reconstruction. -/
theorem quadFormRe_reconstructBeamformer_le {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (Φ : Matrix (Fin N) (Fin N) ℂ) {W : Fin K → Matrix (Fin M) (Fin M) ℂ}
    {j : Fin K} (hWj : (W j).PosSemidef) (k : Fin K) :
    quadFormRe (Matrix.vecMulVec (reconstructBeamformer ch Φ W j)
      (star (reconstructBeamformer ch Φ W j))) (effectiveCuChannel ch Φ k) ≤
      quadFormRe (W j) (effectiveCuChannel ch Φ k) :=
  quadFormRe_rankOne_projection_le hWj (effectiveCuChannel ch Φ j) (effectiveCuChannel ch Φ k)

/-- For any feasible solution $(\{\boldsymbol{W}_k^{\mathrm{I}*}\}_{k=1}^K,
\boldsymbol{R}_0^{\mathrm{I}*})$ to the SDR-relaxed Type-I subproblem under fixed phase shifts
$\boldsymbol{\Phi}$, the reconstructed rank-one pair
$(\{\tilde{\boldsymbol{w}}_k^{\mathrm{I}*}\}_{k=1}^K, \tilde{\boldsymbol{R}}_0^{\mathrm{I}*})$ is
Type-I feasible under $\boldsymbol{\Phi}$ and achieves the exact same sensing beampattern gain at
every target. -/
theorem feasibleTypeI_reconstruct_of_feasibleTypeISdr {M N K Q L : ℕ}
    {ch : IrsIsacChannel M N K Q L} (hnoise : ∀ k : Fin K, 0 < ch.noiseVar k)
    (hgamma : ∀ k : Fin K, 0 < ch.sinrThresh k)
    {W : Fin K → Matrix (Fin M) (Fin M) ℂ} {R0 : Matrix (Fin M) (Fin M) ℂ} {φ : Fin N → ℝ}
    (hfeas : FeasibleTypeISdr ch (phaseMatrix φ) W R0) :
    FeasibleTypeI ch (reconstructBeamformer ch (phaseMatrix φ) W)
      (reconstructSensingCov ch (phaseMatrix φ) W R0) φ ∧
    (∀ l : Fin L,
      beampatternGain ch (phaseMatrix φ) (reconstructSensingCov ch (phaseMatrix φ) W R0)
        (reconstructBeamformer ch (phaseMatrix φ) W) l =
      quadFormRe (sdpTotalCov R0 W) (effectiveTargetChannel ch (phaseMatrix φ) l)) := by
  rcases hfeas with ⟨hR0, hW, hpow, hsinr, hclut, hcross⟩
  refine ⟨⟨posSemidef_reconstructSensingCov ch (phaseMatrix φ) hW hR0, ?_, ?_, ?_, ?_⟩, fun l ↦ ?_⟩
  · rw [transmitPower_reconstructSensingCov]
    exact hpow
  · intro k
    rw [sinrTypeI_ge_iff (hnoise k) (hgamma k),
      quadFormRe_reconstructBeamformer_eq ch (phaseMatrix φ) (hW k)]
    have hsum : ∑ j ∈ Finset.univ.erase k,
          quadFormRe (Matrix.vecMulVec (reconstructBeamformer ch (phaseMatrix φ) W j)
            (star (reconstructBeamformer ch (phaseMatrix φ) W j)))
            (effectiveCuChannel ch (phaseMatrix φ) k) ≤
        ∑ j ∈ Finset.univ.erase k,
          quadFormRe (W j) (effectiveCuChannel ch (phaseMatrix φ) k) :=
      Finset.sum_le_sum fun j _ ↦
        quadFormRe_reconstructBeamformer_le ch (phaseMatrix φ) (hW j) k
    have hk := hsinr k
    linarith
  · intro q
    rw [clutterPower_def, totalCov_reconstructSensingCov]
    exact hclut q
  · have hcc : crossCorrRe ch (phaseMatrix φ)
        (reconstructSensingCov ch (phaseMatrix φ) W R0)
        (reconstructBeamformer ch (phaseMatrix φ) W) =
        sdpCrossCorrRe ch (phaseMatrix φ) R0 W := by
      simp only [crossCorrRe_def, crossCorrComplex_def, crossCorrCoeff_def,
        sdpCrossCorrRe_def, sdpCrossCorrComplex_def, totalCov_reconstructSensingCov]
    rw [hcc]
    exact hcross
  · rw [beampatternGain_def, totalCov_reconstructSensingCov]

/-- Minimum target beampattern gain is identically preserved by rank-one reconstruction. -/
theorem minBeampatternGain_reconstruct_eq {M N K Q L : ℕ} (hL : 0 < L)
    (ch : IrsIsacChannel M N K Q L) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (W : Fin K → Matrix (Fin M) (Fin M) ℂ) (R0 : Matrix (Fin M) (Fin M) ℂ) :
    minBeampatternGain hL ch Φ (reconstructSensingCov ch Φ W R0)
        (reconstructBeamformer ch Φ W) =
      sdpMinBeampatternGain hL ch Φ R0 W := by
  simp only [minBeampatternGain_def, sdpMinBeampatternGain_def, beampatternGain_def,
    totalCov_reconstructSensingCov]

/-! ### Optimality, Attainment, and Zero SDR Relaxation Gap -/

/-- Optimal Type-I minimum beampattern gain for fixed IRS phase angles `φ`. -/
noncomputable def optValTypeIFixedPhase {M N K Q L : ℕ} (hL : 0 < L)
    (ch : IrsIsacChannel M N K Q L) (φ : Fin N → ℝ) : ℝ :=
  sSup {v : ℝ | ∃ w R0, FeasibleTypeI ch w R0 φ ∧ v = minBeampatternGain hL ch (phaseMatrix φ) R0 w}

/-- Optimal minimum beampattern gain of the SDR-relaxed Type-I subproblem under fixed `Φ`. -/
noncomputable def optValTypeISdr {M N K Q L : ℕ} (hL : 0 < L)
    (ch : IrsIsacChannel M N K Q L) (Φ : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  sSup {v : ℝ | ∃ W R0, FeasibleTypeISdr ch Φ W R0 ∧ v = sdpMinBeampatternGain hL ch Φ R0 W}

/-- Under fixed IRS phase shifts $\boldsymbol{\Phi}$, the optimal objective value of the
SDR-relaxed Type-I subproblem equals that of the original rank-one problem. -/
theorem optValTypeISdr_eq_optValTypeIFixedPhase {M N K Q L : ℕ} (hL : 0 < L)
    (ch : IrsIsacChannel M N K Q L) (hnoise : ∀ k : Fin K, 0 < ch.noiseVar k)
    (hgamma : ∀ k : Fin K, 0 < ch.sinrThresh k) (φ : Fin N → ℝ) :
    optValTypeISdr hL ch (phaseMatrix φ) = optValTypeIFixedPhase hL ch φ := by
  rw [optValTypeISdr, optValTypeIFixedPhase]
  congr 1
  ext v
  constructor
  · rintro ⟨W, R0, hfeas, rfl⟩
    exact ⟨reconstructBeamformer ch (phaseMatrix φ) W,
      reconstructSensingCov ch (phaseMatrix φ) W R0,
      (feasibleTypeI_reconstruct_of_feasibleTypeISdr hnoise hgamma hfeas).1,
      (minBeampatternGain_reconstruct_eq hL ch (phaseMatrix φ) W R0).symm⟩
  · rintro ⟨w, R0, hfeas, rfl⟩
    exact ⟨fun k ↦ Matrix.vecMulVec (w k) (star (w k)), R0,
      ((feasibleTypeI_iff_feasibleTypeIRankOneSdr hnoise hgamma w R0 φ).mp hfeas).1,
      (sdpMinBeampatternGain_vecMulVec hL ch (phaseMatrix φ) R0 w).symm⟩

/-- If $(\{\boldsymbol{W}_k^{\mathrm{I}*}\}_{k=1}^K, \boldsymbol{R}_0^{\mathrm{I}*})$ is an optimal
solution to the SDR-relaxed Type-I subproblem under fixed phase shifts $\boldsymbol{\Phi}$, then
$(\{\tilde{\boldsymbol{w}}_k^{\mathrm{I}*}\}_{k=1}^K, \tilde{\boldsymbol{R}}_0^{\mathrm{I}*})$ is
an optimal solution to the Type-I problem under $\boldsymbol{\Phi}$, and its rank-one outer-product
lift is optimal among all rank-one matrix solutions. -/
theorem lemma1_rankOne_reconstruction {M N K Q L : ℕ} (hL : 0 < L)
    {ch : IrsIsacChannel M N K Q L} (hnoise : ∀ k : Fin K, 0 < ch.noiseVar k)
    (hgamma : ∀ k : Fin K, 0 < ch.sinrThresh k)
    {W : Fin K → Matrix (Fin M) (Fin M) ℂ} {R0 : Matrix (Fin M) (Fin M) ℂ} {φ : Fin N → ℝ}
    (hfeas : FeasibleTypeISdr ch (phaseMatrix φ) W R0)
    (hopt : ∀ W' R0', FeasibleTypeISdr ch (phaseMatrix φ) W' R0' →
      sdpMinBeampatternGain hL ch (phaseMatrix φ) R0' W' ≤
        sdpMinBeampatternGain hL ch (phaseMatrix φ) R0 W) :
    let wTilde := reconstructBeamformer ch (phaseMatrix φ) W
    let R0Tilde := reconstructSensingCov ch (phaseMatrix φ) W R0
    FeasibleTypeI ch wTilde R0Tilde φ ∧
    (∀ w' R0', FeasibleTypeI ch w' R0' φ →
      minBeampatternGain hL ch (phaseMatrix φ) R0' w' ≤
        minBeampatternGain hL ch (phaseMatrix φ) R0Tilde wTilde) ∧
    FeasibleTypeIRankOneSdr ch (phaseMatrix φ)
      (fun k ↦ Matrix.vecMulVec (wTilde k) (star (wTilde k))) R0Tilde ∧
    (∀ W' R0', FeasibleTypeIRankOneSdr ch (phaseMatrix φ) W' R0' →
      sdpMinBeampatternGain hL ch (phaseMatrix φ) R0' W' ≤
        sdpMinBeampatternGain hL ch (phaseMatrix φ) R0Tilde
          (fun k ↦ Matrix.vecMulVec (wTilde k) (star (wTilde k)))) := by
  intro wTilde R0Tilde
  have hrec := (feasibleTypeI_reconstruct_of_feasibleTypeISdr hnoise hgamma hfeas).1
  have hobj_eq : minBeampatternGain hL ch (phaseMatrix φ) R0Tilde wTilde =
      sdpMinBeampatternGain hL ch (phaseMatrix φ) R0 W :=
    minBeampatternGain_reconstruct_eq hL ch (phaseMatrix φ) W R0
  have hopt_w : ∀ w' R0', FeasibleTypeI ch w' R0' φ →
      minBeampatternGain hL ch (phaseMatrix φ) R0' w' ≤
        minBeampatternGain hL ch (phaseMatrix φ) R0Tilde wTilde := by
    intro w' R0' hw'
    have hsdr' := ((feasibleTypeI_iff_feasibleTypeIRankOneSdr hnoise hgamma w' R0' φ).mp hw').1
    rw [hobj_eq, ← sdpMinBeampatternGain_vecMulVec hL ch (phaseMatrix φ) R0' w']
    exact hopt _ R0' hsdr'
  have hrank1 := (feasibleTypeI_iff_feasibleTypeIRankOneSdr hnoise hgamma wTilde R0Tilde φ).mp hrec
  refine ⟨hrec, hopt_w, hrank1, fun W' R0' hW' ↦ ?_⟩
  rw [sdpMinBeampatternGain_vecMulVec, hobj_eq]
  exact hopt W' R0' hW'.1

/-- Whenever the Type-I problem is feasible at fixed IRS phase angles `φ`, an optimal BS
beamforming and sensing covariance pair `(w*, R0*)` exists unconditionally. -/
theorem exists_optimal_feasibleTypeIFixedPhase {M N K Q L : ℕ} (hL : 0 < L)
    {ch : IrsIsacChannel M N K Q L} (hnoise : ∀ k : Fin K, 0 < ch.noiseVar k)
    (hgamma : ∀ k : Fin K, 0 < ch.sinrThresh k) {φ : Fin N → ℝ}
    (hfeas : ∃ w₀ R0₀, FeasibleTypeI ch w₀ R0₀ φ) :
    ∃ (w : Fin K → Fin M → ℂ) (R0 : Matrix (Fin M) (Fin M) ℂ),
      FeasibleTypeI ch w R0 φ ∧
      ∀ w' R0', FeasibleTypeI ch w' R0' φ →
        minBeampatternGain hL ch (phaseMatrix φ) R0' w' ≤
          minBeampatternGain hL ch (phaseMatrix φ) R0 w := by
  rcases hfeas with ⟨w₀, R0₀, h0⟩
  have hsdr₀ := ((feasibleTypeI_iff_feasibleTypeIRankOneSdr hnoise hgamma w₀ R0₀ φ).mp h0).1
  obtain ⟨W, R0, hW_feas, hW_opt⟩ := exists_optimal_feasibleTypeISdr hL ch (phaseMatrix φ)
    ⟨_, R0₀, hsdr₀⟩
  have hlem := lemma1_rankOne_reconstruction hL hnoise hgamma hW_feas hW_opt
  exact ⟨_, _, hlem.1, hlem.2.1⟩

end Papers.arxiv_2208_03970
