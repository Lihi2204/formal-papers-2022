module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoqian Gong, Benedetto Piccoli, "A
   measure model for the spread of viral infections with mutations", arXiv:2203.14515 (v1),
   https://arxiv.org/abs/2203.14515. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2203_14515.Defs
public import Papers.arxiv_2203_14515.BarycenterExample
public import Papers.arxiv_2203_14515.QuantileExample
public import Papers.arxiv_2203_14515.QuantileLipschitz
public import Papers.arxiv_2203_14515.QuantileUniqueness
public import Papers.arxiv_2203_14515.ViralExamples
public import Papers.arxiv_2203_14515.ViralRescaled
public import Papers.arxiv_2203_14515.ViralBox

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Support
import Papers.arxiv_2203_14515.CoupledBounds
import Papers.arxiv_2203_14515.CoupledUniqueness
import Papers.arxiv_2203_14515.LatticeApprox
import TauCeti.MeasureTheory.Measure.Support

/-!
# Proposition 4.1: Well-Posedness of the Viral Infection Model with Mutations

Formalizes Proposition 4.1 of Xiaoqian Gong and Benedetto Piccoli, *A measure model for the spread
of viral infections with mutations* (`arXiv:2203.14515v1`, Section 4, lines 919–1042): existence of
a physical-domain Lipschitz semigroup of weak solutions to the coupled ODE-MDE viral mutation model
(`eq:ODE-MDE_exmp`) with quantile PVF `V_φ` (`eq:MDE-cum-phi`), uniform Cauchy convergence of the
un-rescaled Euler-LAS approximations, uniqueness of Euler-LAS-compatible solutions, total population
conservation, and a concrete nontrivial non-vacuity witness, all under standard Lean axioms.
-/

namespace Papers.arxiv_2203_14515

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal Topology

public section

noncomputable section

/-! ### 1. Physical State Metric, Viral Semigroup Definition, and Euler-LAS Curves -/

/-- Two-dimensional Euclidean state constructor `(S, R) ↦ WithLp.toLp 2 ![S, R]` in `ℝ^2`. -/
def mkState2 (S R : ℝ) : Euc 2 := WithLp.toLp 2 ![S, R]

theorem mkState2_def (S R : ℝ) : mkState2 S R = WithLp.toLp 2 ![S, R] := by rfl

@[simp] theorem mkState2_0 (S R : ℝ) : mkState2 S R 0 = S := by rfl

@[simp] theorem mkState2_1 (S R : ℝ) : mkState2 S R 1 = R := by rfl

/-- Metric on the viral state space `ℝ^2 × 𝓜(ℝ)` induced by the Euclidean norm on `(S, R)` and the
generalized Wasserstein distance `W^g` on `I` (Section 4, lines 932–934 and 1039–1040). -/
def viralStateDist (p q : ℝ × ℝ × Measure (Euc 1)) : ℝ :=
  ‖mkState2 p.1 p.2.1 - mkState2 q.1 q.2.1‖ + gWassDist p.2.2 q.2.2

theorem viralStateDist_def (p q : ℝ × ℝ × Measure (Euc 1)) :
    viralStateDist p q = ‖mkState2 p.1 p.2.1 - mkState2 q.1 q.2.1‖ + gWassDist p.2.2 q.2.2 := by
  rfl

theorem viralStateDist_nonneg (p q : ℝ × ℝ × Measure (Euc 1)) : 0 ≤ viralStateDist p q :=
  add_nonneg (norm_nonneg _) (gWassDist_nonneg _ _)

theorem viralStateDist_comm (p q : ℝ × ℝ × Measure (Euc 1)) :
    viralStateDist p q = viralStateDist q p := by
  rw [viralStateDist_def, viralStateDist_def, norm_sub_rev,
    gWassDist_comm continuous_edist.measurable]

theorem viralStateDist_triangle (p q r : ℝ × ℝ × Measure (Euc 1))
    [IsFiniteMeasure p.2.2] [IsFiniteMeasure q.2.2] [IsFiniteMeasure r.2.2] :
    viralStateDist p r ≤ viralStateDist p q + viralStateDist q r := by
  rw [viralStateDist_def, viralStateDist_def, viralStateDist_def]
  linarith [norm_sub_le_norm_sub_add_norm_sub (mkState2 p.1 p.2.1) (mkState2 q.1 q.2.1)
      (mkState2 r.1 r.2.1),
    gWassDist_triangle continuous_edist.measurable p.2.2 q.2.2 r.2.2]

theorem viralStateDist_eq_zero_iff (p q : ℝ × ℝ × Measure (Euc 1))
    [IsFiniteMeasure p.2.2] [IsFiniteMeasure q.2.2] :
    viralStateDist p q = 0 ↔ p = q := by
  rw [viralStateDist_def]
  constructor
  · intro h
    have hn : ‖mkState2 p.1 p.2.1 - mkState2 q.1 q.2.1‖ = 0 :=
      le_antisymm (by linarith [gWassDist_nonneg p.2.2 q.2.2]) (norm_nonneg _)
    have hw : gWassDist p.2.2 q.2.2 = 0 :=
      le_antisymm (by linarith [norm_nonneg (mkState2 p.1 p.2.1 - mkState2 q.1 q.2.1)])
        (gWassDist_nonneg _ _)
    have h2 : mkState2 p.1 p.2.1 = mkState2 q.1 q.2.1 := sub_eq_zero.mp (norm_eq_zero.mp hn)
    have hS : p.1 = q.1 := by simpa [mkState2_0] using congrArg (fun v : Euc 2 ↦ v 0) h2
    have hR : p.2.1 = q.2.1 := by simpa [mkState2_1] using congrArg (fun v : Euc 2 ↦ v 1) h2
    have hI : p.2.2 = q.2.2 := (gWassDist_eq_zero_iff p.2.2 q.2.2).mp hw
    cases p with | mk p1 p2 => cases p2 with | mk p21 p22 =>
    cases q with | mk q1 q2 => cases q2 with | mk q21 q22 =>
    simp only at hS hR hI; rw [hS, hR, hI]
  · rintro rfl; simp [gWassDist_self]

/-- Un-rescaled Euler-LAS approximation curve `(S^N(t), R^N(t), e^{-M_ν t} J^N(t))` for the viral
mutation ODE-MDE system with box cutoff radius `K`. -/
def viralEulerLASCurve (N : ℕ) (Npop Mν K : ℝ) (φ β ν : ℝ → ℝ)
    (S₀ R₀ : ℝ) (I₀ : Measure (Euc 1)) (t : ℝ) : ℝ × ℝ × Measure (Euc 1) :=
  let p := eulerLASCurve N (viralRescaledG Npop β ν Mν K) (liftPVF1D (quantilePVF φ))
    (viralRescaledS Npop β ν Mν K) (mkState3 S₀ R₀ 1) I₀ t
  (p.1 0, p.1 1, ENNReal.ofReal (Real.exp (-Mν * t)) • p.2)

theorem viralEulerLASCurve_def (N : ℕ) (Npop Mν K : ℝ) (φ β ν : ℝ → ℝ)
    (S₀ R₀ : ℝ) (I₀ : Measure (Euc 1)) (t : ℝ) :
    viralEulerLASCurve N Npop Mν K φ β ν S₀ R₀ I₀ t =
      let p := eulerLASCurve N (viralRescaledG Npop β ν Mν K) (liftPVF1D (quantilePVF φ))
        (viralRescaledS Npop β ν Mν K) (mkState3 S₀ R₀ 1) I₀ t
      (p.1 0, p.1 1, ENNReal.ofReal (Real.exp (-Mν * t)) • p.2) := by rfl

/-- Physical-domain Lipschitz semigroup for the viral mutation ODE-MDE system (`eq:ODE-MDE_exmp`)
on `[0, T] × ℝ≥0 × ℝ≥0 × 𝓜_c(ℝ)`. -/
def IsViralLipschitzSemigroup (Npop : ℝ)
    (V : Measure (Euc 1) → Measure (TangentEuc 1)) (β ν : ℝ → ℝ) (T : ℝ)
    (Ψ : ℝ → ℝ → ℝ → Measure (Euc 1) → ℝ × ℝ × Measure (Euc 1)) : Prop :=
  (∀ S₀ R₀ I₀, 0 ≤ S₀ → 0 ≤ R₀ → IsCompactFiniteMeasure I₀ →
    Ψ 0 S₀ R₀ I₀ = (S₀, R₀, I₀)) ∧
  (∀ S₀ R₀ I₀, 0 ≤ S₀ → 0 ≤ R₀ → IsCompactFiniteMeasure I₀ →
    ∀ t ∈ Icc 0 T, 0 ≤ (Ψ t S₀ R₀ I₀).1 ∧ 0 ≤ (Ψ t S₀ R₀ I₀).2.1 ∧
      IsCompactFiniteMeasure (Ψ t S₀ R₀ I₀).2.2) ∧
  (∀ S₀ R₀ I₀, 0 ≤ S₀ → 0 ≤ R₀ → IsCompactFiniteMeasure I₀ →
    ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, t₁ + t₂ ≤ T →
      Ψ t₁ (Ψ t₂ S₀ R₀ I₀).1 (Ψ t₂ S₀ R₀ I₀).2.1 (Ψ t₂ S₀ R₀ I₀).2.2 =
        Ψ (t₁ + t₂) S₀ R₀ I₀) ∧
  (∀ S₀ R₀ I₀, 0 ≤ S₀ → 0 ≤ R₀ → IsCompactFiniteMeasure I₀ →
    IsViralModelSolution Npop V β ν T S₀ R₀ I₀
      (fun t ↦ (Ψ t S₀ R₀ I₀).1) (fun t ↦ (Ψ t S₀ R₀ I₀).2.1) (fun t ↦ (Ψ t S₀ R₀ I₀).2.2)) ∧
  ∀ R > (0 : ℝ), ∀ M > (0 : ℝ), ∃ C > (0 : ℝ),
    ∀ S₁ R₁ S₂ R₂ : ℝ, ∀ I₁ I₂ : Measure (Euc 1),
      0 ≤ S₁ → S₁ ≤ M → 0 ≤ R₁ → R₁ ≤ M →
      0 ≤ S₂ → S₂ ≤ M → 0 ≤ R₂ → R₂ ≤ M →
      IsCompactFiniteMeasure I₁ → IsCompactFiniteMeasure I₂ →
      I₁.support ⊆ Metric.ball 0 R → I₂.support ⊆ Metric.ball 0 R →
      I₁.real univ + I₂.real univ ≤ M →
      ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T,
        ‖mkState2 (Ψ t₁ S₁ R₁ I₁).1 (Ψ t₁ S₁ R₁ I₁).2.1‖ ≤ C ∧
        (Ψ t₁ S₁ R₁ I₁).2.2.support ⊆ Metric.ball 0 C ∧
        (Ψ t₁ S₁ R₁ I₁).2.2.real univ ≤ C ∧
        viralStateDist (Ψ t₁ S₁ R₁ I₁) (Ψ t₁ S₂ R₂ I₂) ≤
          Real.exp (C * t₁) * viralStateDist (S₁, R₁, I₁) (S₂, R₂, I₂) ∧
        viralStateDist (Ψ t₁ S₁ R₁ I₁) (Ψ t₂ S₁ R₁ I₁) ≤ C * |t₁ - t₂|

theorem isViralLipschitzSemigroup_iff {Npop : ℝ}
    {V : Measure (Euc 1) → Measure (TangentEuc 1)} {β ν : ℝ → ℝ} {T : ℝ}
    {Ψ : ℝ → ℝ → ℝ → Measure (Euc 1) → ℝ × ℝ × Measure (Euc 1)} :
    IsViralLipschitzSemigroup Npop V β ν T Ψ ↔
      (∀ S₀ R₀ I₀, 0 ≤ S₀ → 0 ≤ R₀ → IsCompactFiniteMeasure I₀ →
        Ψ 0 S₀ R₀ I₀ = (S₀, R₀, I₀)) ∧
      (∀ S₀ R₀ I₀, 0 ≤ S₀ → 0 ≤ R₀ → IsCompactFiniteMeasure I₀ →
        ∀ t ∈ Icc 0 T, 0 ≤ (Ψ t S₀ R₀ I₀).1 ∧ 0 ≤ (Ψ t S₀ R₀ I₀).2.1 ∧
          IsCompactFiniteMeasure (Ψ t S₀ R₀ I₀).2.2) ∧
      (∀ S₀ R₀ I₀, 0 ≤ S₀ → 0 ≤ R₀ → IsCompactFiniteMeasure I₀ →
        ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, t₁ + t₂ ≤ T →
          Ψ t₁ (Ψ t₂ S₀ R₀ I₀).1 (Ψ t₂ S₀ R₀ I₀).2.1 (Ψ t₂ S₀ R₀ I₀).2.2 =
            Ψ (t₁ + t₂) S₀ R₀ I₀) ∧
      (∀ S₀ R₀ I₀, 0 ≤ S₀ → 0 ≤ R₀ → IsCompactFiniteMeasure I₀ →
        IsViralModelSolution Npop V β ν T S₀ R₀ I₀
          (fun t ↦ (Ψ t S₀ R₀ I₀).1) (fun t ↦ (Ψ t S₀ R₀ I₀).2.1) (fun t ↦ (Ψ t S₀ R₀ I₀).2.2)) ∧
      ∀ R > (0 : ℝ), ∀ M > (0 : ℝ), ∃ C > (0 : ℝ),
        ∀ S₁ R₁ S₂ R₂ : ℝ, ∀ I₁ I₂ : Measure (Euc 1),
          0 ≤ S₁ → S₁ ≤ M → 0 ≤ R₁ → R₁ ≤ M →
          0 ≤ S₂ → S₂ ≤ M → 0 ≤ R₂ → R₂ ≤ M →
          IsCompactFiniteMeasure I₁ → IsCompactFiniteMeasure I₂ →
          I₁.support ⊆ Metric.ball 0 R → I₂.support ⊆ Metric.ball 0 R →
          I₁.real univ + I₂.real univ ≤ M →
          ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T,
            ‖mkState2 (Ψ t₁ S₁ R₁ I₁).1 (Ψ t₁ S₁ R₁ I₁).2.1‖ ≤ C ∧
            (Ψ t₁ S₁ R₁ I₁).2.2.support ⊆ Metric.ball 0 C ∧
            (Ψ t₁ S₁ R₁ I₁).2.2.real univ ≤ C ∧
            viralStateDist (Ψ t₁ S₁ R₁ I₁) (Ψ t₁ S₂ R₂ I₂) ≤
              Real.exp (C * t₁) * viralStateDist (S₁, R₁, I₁) (S₂, R₂, I₂) ∧
            viralStateDist (Ψ t₁ S₁ R₁ I₁) (Ψ t₂ S₁ R₁ I₁) ≤ C * |t₁ - t₂| := by
  rfl

/-! ### 2. Norm, Scaling-Invariance, and Limit Helpers -/

private lemma norm_mkState2_sub_le_euc3 (x y : Euc 3) :
    ‖mkState2 (x 0) (x 1) - mkState2 (y 0) (y 1)‖ ≤ ‖x - y‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_three, PiLp.sub_apply,
    mkState2_0, mkState2_1, Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (x 2 - y 2)]

private lemma norm_mkState3_sub_eq_mkState2 (S₁ R₁ S₂ R₂ z : ℝ) :
    ‖mkState3 S₁ R₁ z - mkState3 S₂ R₂ z‖ = ‖mkState2 S₁ R₁ - mkState2 S₂ R₂‖ := by
  have hsq : ‖mkState3 S₁ R₁ z - mkState3 S₂ R₂ z‖ ^ 2 =
      ‖mkState2 S₁ R₁ - mkState2 S₂ R₂‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_three, PiLp.sub_apply,
      mkState2_0, mkState2_1, mkState3_0, mkState3_1, mkState3_2, sub_self, norm_zero,
      zero_pow (by norm_num : 2 ≠ 0), add_zero]
  nlinarith [norm_nonneg (mkState3 S₁ R₁ z - mkState3 S₂ R₂ z),
    norm_nonneg (mkState2 S₁ R₁ - mkState2 S₂ R₂)]

private lemma norm_mkState2_le_euc3 (x : Euc 3) : ‖mkState2 (x 0) (x 1)‖ ≤ ‖x‖ := by
  have h := norm_mkState2_sub_le_euc3 x 0
  have h0 : mkState2 (0 : ℝ) 0 = 0 := by ext i; fin_cases i <;> simp [mkState2_0, mkState2_1]
  simpa [h0] using h

private lemma norm_mkState3_le (S R z : ℝ) : ‖mkState3 S R z‖ ≤ |S| + |R| + |z| := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity)]
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, mkState3_0, mkState3_1, mkState3_2,
    Real.norm_eq_abs, sq_abs]
  nlinarith [abs_nonneg S, abs_nonneg R, abs_nonneg z, sq_abs S, sq_abs R, sq_abs z]

private lemma abs_exp_neg_mul_sub_le {Mν t₁ t₂ : ℝ} (hMν : 0 ≤ Mν) (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    |Real.exp (-Mν * t₁) - Real.exp (-Mν * t₂)| ≤ Mν * |t₁ - t₂| := by
  have hle : ∀ a b : ℝ, 0 ≤ a → a ≤ b → Real.exp (-b) - Real.exp (-a) ≤ 0 ∧
      Real.exp (-a) - Real.exp (-b) ≤ b - a := fun a b ha hab ↦ by
    refine ⟨sub_nonpos.mpr (Real.exp_le_exp.mpr (by linarith)), ?_⟩
    have h1 : 1 - (b - a) ≤ Real.exp (-(b - a)) := by linarith [Real.add_one_le_exp (-(b - a))]
    have h2 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h3 : Real.exp (-b) = Real.exp (-a) * Real.exp (-(b - a)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h3]; nlinarith [Real.exp_pos (-a)]
  rcases le_total t₁ t₂ with h12 | h21
  · have h := hle (Mν * t₁) (Mν * t₂) (mul_nonneg hMν ht₁) (mul_le_mul_of_nonneg_left h12 hMν)
    rw [show -Mν * t₁ = -(Mν * t₁) by ring, show -Mν * t₂ = -(Mν * t₂) by ring,
      abs_of_nonneg (by linarith [h.1]), abs_of_nonpos (sub_nonpos.mpr h12)]
    linarith [h.2]
  · have h := hle (Mν * t₂) (Mν * t₁) (mul_nonneg hMν ht₂) (mul_le_mul_of_nonneg_left h21 hMν)
    rw [show -Mν * t₁ = -(Mν * t₁) by ring, show -Mν * t₂ = -(Mν * t₂) by ring,
      abs_sub_comm, abs_of_nonneg (by linarith [h.1]), abs_of_nonneg (sub_nonneg.mpr h21)]
    linarith [h.2]

private lemma spaceApprox_smul {n : ℕ} (N : ℕ) (r : ℝ≥0∞) (μ : Measure (Euc n)) :
    spaceApprox N (r • μ) = r • spaceApprox N μ := by
  rw [spaceApprox_def, spaceApprox_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_apply, smul_eq_mul, smul_smul]

private lemma viralStateDist_unrescale_le {Mν t : ℝ} (hMν : 0 ≤ Mν) (ht : 0 ≤ t)
    (p q : Euc 3 × Measure (Euc 1)) [IsFiniteMeasure p.2] [IsFiniteMeasure q.2] :
    viralStateDist (p.1 0, p.1 1, ENNReal.ofReal (Real.exp (-Mν * t)) • p.2)
      (q.1 0, q.1 1, ENNReal.ofReal (Real.exp (-Mν * t)) • q.2) ≤ stateDist p q := by
  rw [viralStateDist_def, stateDist_def, gWassDist_smul_ofReal (Real.exp_pos _).le]
  have he_le : Real.exp (-Mν * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  exact add_le_add (norm_mkState2_sub_le_euc3 p.1 q.1)
    (mul_le_of_le_one_left (gWassDist_nonneg _ _) he_le)

private lemma stateDist_scale_le {c : ℝ} (hc_pos : 0 < c) (hc_le : c ≤ 1)
    (p q : Euc 3 × Measure (Euc 1)) [IsFiniteMeasure p.2] [IsFiniteMeasure q.2] :
    stateDist (mkState3 (p.1 0) (p.1 1) (c * p.1 2), ENNReal.ofReal c⁻¹ • p.2)
      (mkState3 (q.1 0) (q.1 1) (c * q.1 2), ENNReal.ofReal c⁻¹ • q.2) ≤
      c⁻¹ * stateDist p q := by
  have h1 : ‖mkState3 (p.1 0) (p.1 1) (c * p.1 2) - mkState3 (q.1 0) (q.1 1) (c * q.1 2)‖ ≤
      ‖p.1 - q.1‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, PiLp.sub_apply,
      mkState3_0, mkState3_1, mkState3_2, Real.norm_eq_abs, sq_abs]
    have hcsq : c ^ 2 ≤ 1 := by nlinarith
    have h3 : (c * p.1 2 - c * q.1 2) ^ 2 ≤ (p.1 2 - q.1 2) ^ 2 := by
      rw [show c * p.1 2 - c * q.1 2 = c * (p.1 2 - q.1 2) by ring, mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) hcsq
    linarith
  have h1c : ‖p.1 - q.1‖ ≤ c⁻¹ * ‖p.1 - q.1‖ :=
    le_mul_of_one_le_left (norm_nonneg _) ((one_le_inv₀ hc_pos).mpr hc_le)
  rw [stateDist_def, stateDist_def, gWassDist_smul_ofReal (inv_nonneg.mpr hc_pos.le)]
  linarith [h1.trans h1c]

/-- Exact scaling invariance of the rescaled Euler-LAS scheme inside a sufficiently large cutoff
box: restarting with `(S₁, R₁, c, J₁)` equals scaling `(S₁, R₁, 1, c • J₁)` by
`(z, J) ↦ (c z, c⁻¹ J)`. -/
private lemma viralRescaled_eulerLAS_scale_invar
    {Npop Mφ Lφ Mβ Lβ Mν Lν T R_init S₁ R₁ M_init K c : ℝ}
    {φ β ν : ℝ → ℝ} (hNpop : 0 < Npop) (hMφ : 0 ≤ Mφ) (hLφ : 0 ≤ Lφ)
    (hMβ : 0 ≤ Mβ) (hLβ : 0 ≤ Lβ) (hMν : 0 ≤ Mν) (hLν : 0 ≤ Lν)
    (hφ_meas : Measurable φ) (hφ_bdd : ∀ u ∈ Ioo (0 : ℝ) 1, |φ u| ≤ Mφ)
    (hφ_lip : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1, |φ u - φ v| ≤ Lφ * |u - v|)
    (hβ_nn : ∀ α, 0 ≤ β α) (hβ_bdd : ∀ α, β α ≤ Mβ)
    (hβ_lip : ∀ α₁ α₂, |β α₁ - β α₂| ≤ Lβ * |α₁ - α₂|)
    (hν_nn : ∀ α, 0 ≤ ν α) (hν_bdd : ∀ α, ν α ≤ Mν)
    (hν_lip : ∀ α₁ α₂, |ν α₁ - ν α₂| ≤ Lν * |α₁ - α₂|)
    (hT : 0 < T) (hR : 0 < R_init) (hS₁ : 0 ≤ S₁) (hR₁ : 0 ≤ R₁) (hMinit : 0 ≤ M_init)
    (hc_pos : 0 < c) (hc_le : c ≤ 1)
    {J₁ : Measure (Euc 1)} (hJ₁ : IsCompactFiniteMeasure J₁)
    (hJ₁_supp : J₁.support ⊆ Metric.ball 0 R_init) (hJ₁_mass : J₁.real univ ≤ M_init)
    (hK : viralBoxRadius Npop Mφ Mβ Mν T R_init S₁ M_init + c⁻¹ ≤ K) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N ≥ N₀, ∀ t ∈ Icc 0 T,
      let pA := eulerLASCurve N (viralRescaledG Npop β ν Mν K) (liftPVF1D (quantilePVF φ))
        (viralRescaledS Npop β ν Mν K) (mkState3 S₁ R₁ c) J₁ t
      let pB := eulerLASCurve N (viralRescaledG Npop β ν Mν K) (liftPVF1D (quantilePVF φ))
        (viralRescaledS Npop β ν Mν K) (mkState3 S₁ R₁ 1) (ENNReal.ofReal c • J₁) t
      pA = (mkState3 (pB.1 0) (pB.1 1) (c * pB.1 2), ENNReal.ofReal c⁻¹ • pB.2) := by
  let gK := viralRescaledG Npop β ν Mν K
  let VK := liftPVF1D (quantilePVF φ)
  let sK := viralRescaledS Npop β ν Mν K
  let I₁ := ENNReal.ofReal c • J₁
  have hc_inv_pos : 0 < c⁻¹ := inv_pos.mpr hc_pos
  have hK_pos : 0 < K := by
    have h0 : 0 ≤ M_init * Real.exp (((S₁ / Npop) * Mβ + Mν) * T) := by positivity
    rw [viralBoxRadius_def] at hK
    linarith [le_max_right (max S₁ (R_init + (Mφ + 1) * T + 3))
      (M_init * Real.exp (((S₁ / Npop) * Mβ + Mν) * T) + 2)]
  have hI₁_cf : IsCompactFiniteMeasure I₁ :=
    isCompactFiniteMeasure_smul hJ₁ ENNReal.ofReal_ne_top
  have hI₁_supp : I₁.support ⊆ Metric.ball 0 R_init :=
    (Measure.support_smul_measure (ENNReal.ofReal c) J₁
      (ENNReal.ofReal_pos.mpr hc_pos).ne').le.trans hJ₁_supp
  have hI₁_mass : I₁.real univ ≤ c * M_init := by
    have := hJ₁.isFiniteMeasure; dsimp only [I₁, Measure.real]
    rw [smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_pos.le]
    exact mul_le_mul_of_nonneg_left hJ₁_mass hc_pos.le
  have hK_c : viralBoxRadius Npop Mφ Mβ Mν T R_init S₁ (c * M_init) ≤ K := by
    refine le_trans ?_ (by linarith : viralBoxRadius Npop Mφ Mβ Mν T R_init S₁ M_init ≤ K)
    rw [viralBoxRadius_def, viralBoxRadius_def]
    refine max_le (le_max_left _ _) (le_trans ?_ (le_max_right _ _))
    have hexp : 0 ≤ Real.exp (((S₁ / Npop) * Mβ + Mν) * T) := (Real.exp_pos _).le
    linarith [mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hMinit hc_le) hexp]
  obtain ⟨hA, hRbar⟩ := viralRescaled_assumptions hNpop hK_pos hMφ hLφ hMβ hLβ hMν hLν
    hφ_meas hφ_bdd hφ_lip hβ_nn hβ_bdd hβ_lip hν_nn hν_bdd hν_lip
  let M_bd : ℝ := max ‖mkState3 S₁ R₁ 1‖ (I₁.real univ) + 1
  obtain ⟨_, _, _, _, _, _, _, _, N₁, hN₁_1, _, _, hbd1⟩ := lemma_3_6_eulerLAS_bounds hA
    (viralRescaledRbar_pos hK_pos) hRbar hT hR (by positivity : 0 < M_bd)
  obtain ⟨N₂, hN₂_1, hbox⟩ := viralRescaled_eulerLAS_in_box hNpop hMφ hMβ hMν hφ_meas hφ_bdd
    hβ_nn hβ_bdd hν_nn hν_bdd hT hR hS₁ hR₁ (mul_nonneg hc_pos.le hMinit) hI₁_cf hI₁_supp hI₁_mass
    hK_c
  have hbox_K : S₁ ≤ K ∧ M_init * Real.exp (((S₁ / Npop) * Mβ + Mν) * T) + c⁻¹ ≤ K := by
    rw [viralBoxRadius_def] at hK
    refine ⟨?_, ?_⟩
    · have h1 := le_max_left S₁ (R_init + (Mφ + 1) * T + 3)
      have h2 := le_max_left (max S₁ (R_init + (Mφ + 1) * T + 3))
        (M_init * Real.exp (((S₁ / Npop) * Mβ + Mν) * T) + 2)
      linarith
    · have h2 := le_max_right (max S₁ (R_init + (Mφ + 1) * T + 3))
        (M_init * Real.exp (((S₁ / Npop) * Mβ + Mν) * T) + 2)
      linarith
  have hstep_scale : ∀ N ≥ max N₁ N₂, ∀ (x : Euc 3) (J : Measure (Euc 1)),
      IsFiniteMeasure J →
      0 ≤ x 0 → x 0 ≤ K → 0 ≤ x 2 → x 2 ≤ 1 → J.real univ ≤ c * K →
      let xA := mkState3 (x 0) (x 1) (c * x 2)
      let JA := ENNReal.ofReal c⁻¹ • J
      gK xA JA = mkState3 ((gK x J) 0) ((gK x J) 1) (c * (gK x J) 2) ∧
      sK JA xA = ENNReal.ofReal c⁻¹ • sK J x := by
    intro N _ x J _ hx0 hx0K hx2 hx21 hJm
    have hJA_fin : IsFiniteMeasure (ENNReal.ofReal c⁻¹ • J) :=
      ⟨by rw [smul_apply, smul_eq_mul]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top J univ)⟩
    have hJ_c : massClamp K J = J :=
      massClamp_eq_self (hJm.trans (mul_le_of_le_one_left hK_pos.le hc_le))
    have hJA_m : (ENNReal.ofReal c⁻¹ • J).real univ ≤ K := by
      dsimp only [Measure.real]
      rw [smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_inv_pos.le]
      exact (mul_le_mul_of_nonneg_left hJm hc_inv_pos.le).trans_eq (by field_simp [hc_pos.ne'])
    have hJA_c : massClamp K (ENNReal.ofReal c⁻¹ • J) = ENNReal.ofReal c⁻¹ • J :=
      massClamp_eq_self hJA_m
    have hcx2_0 : 0 ≤ c * x 2 := mul_nonneg hc_pos.le hx2
    have hcx2_1 : c * x 2 ≤ 1 := by nlinarith
    refine ⟨?_, ?_⟩
    · ext i; fin_cases i
      · change (gK _ _).ofLp 0 = (mkState3 _ _ _).ofLp 0
        simp only [gK, viralRescaledG_def, mkState3_0, mkState3_2, hJ_c, hJA_c,
          clamp0_eq_self hx0 hx0K, clamp0_eq_self hx2 hx21, clamp0_eq_self hcx2_0 hcx2_1,
          integral_smul_measure, ENNReal.toReal_ofReal hc_inv_pos.le, smul_eq_mul]
        field_simp [hc_pos.ne']
      · change (gK _ _).ofLp 1 = (mkState3 _ _ _).ofLp 1
        simp only [gK, viralRescaledG_def, mkState3_0, mkState3_1, mkState3_2, hJ_c, hJA_c,
          clamp0_eq_self hx2 hx21, clamp0_eq_self hcx2_0 hcx2_1,
          integral_smul_measure, ENNReal.toReal_ofReal hc_inv_pos.le, smul_eq_mul]
        field_simp [hc_pos.ne']
      · change (gK _ _).ofLp 2 = (mkState3 _ _ _).ofLp 2
        simp only [gK, viralRescaledG_def, mkState3_2, clamp0_eq_self hx2 hx21,
          clamp0_eq_self hcx2_0 hcx2_1]; ring
    · simp only [sK, viralRescaledS_def, mkState3_0, hJ_c, hJA_c]
      rw [withDensity_smul_measure]
  refine ⟨max N₁ N₂, by omega, fun N hN t ht ↦ ?_⟩
  have hN1 : N₁ ≤ N := by omega
  have hN2 : N₂ ≤ N := by omega
  have hN_1 : 1 ≤ N := by omega
  have hNr : (0 : ℝ) < (N : ℝ) := by positivity
  have hstep_ind : ∀ ℓ : ℕ, (ℓ : ℝ) * timeStep N ≤ T →
      let pA := eulerLASStep N gK VK sK (mkState3 S₁ R₁ c) J₁ ℓ
      let pB := eulerLASStep N gK VK sK (mkState3 S₁ R₁ 1) I₁ ℓ
      pA = (mkState3 (pB.1 0) (pB.1 1) (c * pB.1 2), ENNReal.ofReal c⁻¹ • pB.2) := by
    intro ℓ; induction ℓ with
    | zero =>
      intro _; rw [eulerLASStep_zero, eulerLASStep_zero]
      refine Prod.ext (by ext i; fin_cases i <;> simp [mkState3_0, mkState3_1, mkState3_2]) ?_
      dsimp only [I₁]; rw [spaceApprox_smul, smul_smul,
        ← ENNReal.ofReal_mul hc_inv_pos.le, inv_mul_cancel₀ hc_pos.ne', ENNReal.ofReal_one,
          one_smul]
    | succ k ih =>
      intro hk1
      have hts_nn : 0 ≤ timeStep N := by rw [timeStep_def]; positivity
      have hk : (k : ℝ) * timeStep N ≤ T :=
        (by push_cast; nlinarith : (k : ℝ) * timeStep N ≤ ((k + 1 : ℕ) : ℝ) * timeStep N).trans hk1
      have hbd_k := hbd1 N hN1 (mkState3 S₁ R₁ 1) I₁ hI₁_cf
        (by dsimp only [M_bd]; linarith [le_max_left ‖mkState3 S₁ R₁ 1‖ (I₁.real univ)]) hI₁_supp
        (by dsimp only [M_bd]; linarith [le_max_right ‖mkState3 S₁ R₁ 1‖ (I₁.real univ)])
        k hk 0 ⟨le_rfl, hts_nn⟩
      have hbox_k := hbox N hN2 k hk
      have := hbd_k.1.isFiniteMeasure
      have hJm : (eulerLASStep N gK VK sK (mkState3 S₁ R₁ 1) I₁ k).2.real univ ≤ c * K := by
        have h1 := hbox_k.2.2.2.2.2.2
        have h2 : c * M_init * Real.exp (((S₁ / Npop) * Mβ + Mν) * T) + 1 =
            c * (M_init * Real.exp (((S₁ / Npop) * Mβ + Mν) * T) + c⁻¹) := by
          field_simp [hc_pos.ne']
        exact h1.trans (h2 ▸ mul_le_mul_of_nonneg_left hbox_K.2 hc_pos.le)
      obtain ⟨hg_sc, hs_sc⟩ := hstep_scale N hN _ _ this hbox_k.1 (hbox_k.2.1.trans hbox_K.1)
        hbox_k.2.2.2.1 hbox_k.2.2.2.2.1 hJm
      rw [eulerLASStep_succ, eulerLASStep_succ, ih hk, hg_sc, hs_sc]
      dsimp only [gK, VK, sK]
      refine Prod.ext ?_ ?_
      · ext i; fin_cases i <;>
          simp [mkState3_0, mkState3_1, mkState3_2, PiLp.add_apply, PiLp.smul_apply]
        ring
      · dsimp only
        rw [liftPVF1D_quantilePVF_smul_ofReal hc_inv_pos,
          spaceApprox_smul, smul_add, smul_comm (ENNReal.ofReal (timeStep N)), Finset.smul_sum]
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_apply, smul_eq_mul, smul_smul]
  let ℓ := Nat.floor (t * (N : ℝ))
  have hℓT : (ℓ : ℝ) * timeStep N ≤ T := by
    calc (ℓ : ℝ) * timeStep N = (ℓ : ℝ) / (N : ℝ) := by rw [timeStep_def, mul_one_div]
      _ ≤ (t * (N : ℝ)) / (N : ℝ) :=
          div_le_div_of_nonneg_right (Nat.floor_le (mul_nonneg ht.1 hNr.le)) hNr.le
      _ = t := mul_div_cancel_right₀ t hNr.ne'
      _ ≤ T := ht.2
  have hts_nn : 0 ≤ timeStep N := by rw [timeStep_def]; positivity
  have hbd_ℓ := hbd1 N hN1 (mkState3 S₁ R₁ 1) I₁ hI₁_cf
    (by dsimp only [M_bd]; linarith [le_max_left ‖mkState3 S₁ R₁ 1‖ (I₁.real univ)]) hI₁_supp
    (by dsimp only [M_bd]; linarith [le_max_right ‖mkState3 S₁ R₁ 1‖ (I₁.real univ)])
    ℓ hℓT 0 ⟨le_rfl, hts_nn⟩
  have hbox_ℓ := hbox N hN2 ℓ hℓT
  have := hbd_ℓ.1.isFiniteMeasure
  have hJm : (eulerLASStep N gK VK sK (mkState3 S₁ R₁ 1) I₁ ℓ).2.real univ ≤ c * K := by
    have h1 := hbox_ℓ.2.2.2.2.2.2
    have h2 : c * M_init * Real.exp (((S₁ / Npop) * Mβ + Mν) * T) + 1 =
        c * (M_init * Real.exp (((S₁ / Npop) * Mβ + Mν) * T) + c⁻¹) := by
      field_simp [hc_pos.ne']
    exact h1.trans (h2 ▸ mul_le_mul_of_nonneg_left hbox_K.2 hc_pos.le)
  obtain ⟨hg_sc, hs_sc⟩ := hstep_scale N hN _ _ this hbox_ℓ.1 (hbox_ℓ.2.1.trans hbox_K.1)
    hbox_ℓ.2.2.2.1 hbox_ℓ.2.2.2.2.1 hJm
  change eulerLASCurve N gK VK sK (mkState3 S₁ R₁ c) J₁ t =
    (mkState3 ((eulerLASCurve N gK VK sK (mkState3 S₁ R₁ 1) I₁ t).1 0)
      ((eulerLASCurve N gK VK sK (mkState3 S₁ R₁ 1) I₁ t).1 1)
      (c * (eulerLASCurve N gK VK sK (mkState3 S₁ R₁ 1) I₁ t).1 2),
      ENNReal.ofReal c⁻¹ • (eulerLASCurve N gK VK sK (mkState3 S₁ R₁ 1) I₁ t).2)
  rw [eulerLASCurve_def, eulerLASInterp_def, eulerLASCurve_def, eulerLASInterp_def]
  have hst := hstep_ind ℓ hℓT
  rw [show Nat.floor (t * (N : ℝ)) = ℓ from rfl, hst]
  dsimp only
  rw [hg_sc, hs_sc]
  dsimp only [gK, VK, sK]
  refine Prod.ext ?_ ?_
  · ext i; fin_cases i <;>
      simp [mkState3_0, mkState3_1, mkState3_2, PiLp.add_apply, PiLp.smul_apply]
    ring
  · dsimp only
    rw [liftPVF1D_quantilePVF_smul_ofReal hc_inv_pos,
      spaceApprox_smul, smul_add, smul_comm (ENNReal.ofReal (t - (ℓ : ℝ) * timeStep N)),
      Finset.smul_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_apply, smul_eq_mul, smul_smul]

/-! ### 3. Main Theorem: Proposition 4.1 -/

/-- **Proposition 4.1** (`7_MDECOV_final_version.tex:919–1042`): For the viral mutation ODE-MDE
system (`eq:ODE-MDE_exmp`) with quantile PVF `V_φ` (`eq:MDE-cum-phi`), positive population `N > 0`,
monotone Lipschitz bounded mutation speed `φ`, and non-negative Lipschitz bounded infectivity `β`
and recovery `ν` rates:
1. There exists a physical-domain Lipschitz semigroup `Ψ` of weak solutions on `[0, T]`.
2. Total population `S(t) + |I(t)| + R(t)` is conserved along every semigroup trajectory.
3. For every physical initial datum `(S₀, R₀, I₀)` and every box cutoff radius
   `K ≥ max 1 (viralBoxRadius Npop Mφ Mβ Mν T R_init S₀ M_init)`, the un-rescaled Euler-LAS
   approximations form a uniform Cauchy sequence on `[0, T]` converging uniformly in
   `viralStateDist` to `Ψ · S₀ R₀ I₀`.
4. Uniqueness of Euler-LAS-compatible solutions: any trajectory `(S', R', I')` approximated
   subsequentially in `viralStateDist` by `viralEulerLASCurve` on `[0, T]` coincides with
   `Ψ · S₀ R₀ I₀` on `[0, T]`. -/
theorem proposition_4_1 {Npop T Mφ Lφ Mβ Lβ Mν Lν : ℝ} {φ β ν : ℝ → ℝ}
    (hNpop : 0 < Npop) (hT : 0 < T)
    (hMφ : 0 ≤ Mφ) (hLφ : 0 ≤ Lφ) (hMβ : 0 ≤ Mβ) (hLβ : 0 ≤ Lβ) (hMν : 0 ≤ Mν) (hLν : 0 ≤ Lν)
    (hφ_mono : MonotoneOn φ (Ioo (0 : ℝ) 1)) (hφ_meas : Measurable φ)
    (hφ_bdd : ∀ u ∈ Ioo (0 : ℝ) 1, |φ u| ≤ Mφ)
    (hφ_lip : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1, |φ u - φ v| ≤ Lφ * |u - v|)
    (hβ_nn : ∀ α, 0 ≤ β α) (hβ_bdd : ∀ α, β α ≤ Mβ)
    (hβ_lip : ∀ α₁ α₂, |β α₁ - β α₂| ≤ Lβ * |α₁ - α₂|)
    (hν_nn : ∀ α, 0 ≤ ν α) (hν_bdd : ∀ α, ν α ≤ Mν)
    (hν_lip : ∀ α₁ α₂, |ν α₁ - ν α₂| ≤ Lν * |α₁ - α₂|) :
    ∃ Ψ : ℝ → ℝ → ℝ → Measure (Euc 1) → ℝ × ℝ × Measure (Euc 1),
      IsViralLipschitzSemigroup Npop (liftPVF1D (quantilePVF φ)) β ν T Ψ ∧
      (∀ S₀ R₀ : ℝ, ∀ I₀ : Measure (Euc 1), 0 ≤ S₀ → 0 ≤ R₀ → IsCompactFiniteMeasure I₀ →
        ∀ t ∈ Icc 0 T,
          (Ψ t S₀ R₀ I₀).1 + (Ψ t S₀ R₀ I₀).2.2.real univ + (Ψ t S₀ R₀ I₀).2.1 =
            S₀ + I₀.real univ + R₀) ∧
      (∀ S₀ R₀ R_init M_init K : ℝ, ∀ I₀ : Measure (Euc 1),
        0 ≤ S₀ → 0 ≤ R₀ → 0 < R_init → 0 ≤ M_init → IsCompactFiniteMeasure I₀ →
        I₀.support ⊆ Metric.ball 0 R_init → I₀.real univ ≤ M_init →
        max 1 (viralBoxRadius Npop Mφ Mβ Mν T R_init S₀ M_init) ≤ K →
        (∀ ε > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ t ∈ Icc 0 T,
          viralStateDist (viralEulerLASCurve N Npop Mν K φ β ν S₀ R₀ I₀ t) (Ψ t S₀ R₀ I₀) < ε) ∧
        (∀ ε > (0 : ℝ), ∃ N₀ : ℕ, ∀ N₁ ≥ N₀, ∀ N₂ ≥ N₀, ∀ t ∈ Icc 0 T,
          viralStateDist (viralEulerLASCurve N₁ Npop Mν K φ β ν S₀ R₀ I₀ t)
            (viralEulerLASCurve N₂ Npop Mν K φ β ν S₀ R₀ I₀ t) < ε) ∧
        (∀ u : ℝ → ℝ × ℝ × Measure (Euc 1),
          (∀ t ∈ Icc 0 T, IsCompactFiniteMeasure (u t).2.2) →
          (∃ sub : ℕ → ℕ, StrictMono sub ∧
            ∀ t ∈ Icc 0 T, Tendsto (fun k ↦ viralStateDist
              (viralEulerLASCurve (sub k) Npop Mν K φ β ν S₀ R₀ I₀ t) (u t)) atTop (𝓝 0)) →
          ∀ t ∈ Icc 0 T, u t = Ψ t S₀ R₀ I₀)) := by
  have hβ_cont : Continuous β := (LipschitzWith.of_dist_le_mul (K := ⟨Lβ, hLβ⟩) fun a b ↦ by
    rw [Real.dist_eq]; exact hβ_lip a b).continuous
  have hν_cont : Continuous ν := (LipschitzWith.of_dist_le_mul (K := ⟨Lν, hLν⟩) fun a b ↦ by
    rw [Real.dist_eq]; exact hν_lip a b).continuous
  have hS_ex : ∀ K : ℝ, 0 < K →
      ∃ S : ℝ → Euc 3 → Measure (Euc 1) → Euc 3 × Measure (Euc 1),
        IsLipschitzSemigroupWith (viralRescaledG Npop β ν Mν K) (liftPVF1D (quantilePVF φ))
          (viralRescaledS Npop β ν Mν K) T (viralRescaledRbar Npop Mβ Mν K) S ∧
        (∀ x : Euc 3, ∀ μ : Measure (Euc 1), IsCompactFiniteMeasure μ →
          ∀ ε > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ t ∈ Icc 0 T,
            stateDist (eulerLASCurve N (viralRescaledG Npop β ν Mν K) (liftPVF1D (quantilePVF φ))
              (viralRescaledS Npop β ν Mν K) x μ t) (S t x μ) < ε) := fun K hK ↦ by
    obtain ⟨hA, hRbar⟩ := viralRescaled_assumptions hNpop hK hMφ hLφ hMβ hLβ hMν hLν
      hφ_meas hφ_bdd hφ_lip hβ_nn hβ_bdd hβ_lip hν_nn hν_bdd hν_lip
    obtain ⟨S, hS, hfull, _, _⟩ := eulerLAS_unique_semigroup_quantilePVF hA
      (viralRescaledRbar_pos hK) hRbar hT hLφ hMφ hφ_mono hφ_meas hφ_lip hφ_bdd
    exact ⟨S, hS, hfull⟩
  choose S_res hS_semi hS_full using hS_ex
  have hS_cf : ∀ {K : ℝ} (hK : 0 < K) (x : Euc 3) (μ : Measure (Euc 1)),
      IsCompactFiniteMeasure μ → ∀ t ∈ Icc 0 T, IsCompactFiniteMeasure (S_res K hK t x μ).2 := by
    intro K hK x μ hμ t ht
    exact ((isODEMDESolution_iff.mp ((isLipschitzSemigroupWith_iff.mp
      (hS_semi K hK)).2.2.1 x μ hμ)).2.2.2.1.choose_spec.2 t ht).1
  have hS_indep : ∀ {S₀ R₀ R_init M_init K₁ K₂ : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
      {I₀ : Measure (Euc 1)}, 0 ≤ S₀ → 0 ≤ R₀ → 0 < R_init → 0 ≤ M_init →
      IsCompactFiniteMeasure I₀ → I₀.support ⊆ Metric.ball 0 R_init → I₀.real univ ≤ M_init →
      viralBoxRadius Npop Mφ Mβ Mν T R_init S₀ M_init ≤ K₁ →
      viralBoxRadius Npop Mφ Mβ Mν T R_init S₀ M_init ≤ K₂ →
      ∀ t ∈ Icc 0 T, S_res K₁ hK₁ t (mkState3 S₀ R₀ 1) I₀ =
        S_res K₂ hK₂ t (mkState3 S₀ R₀ 1) I₀ := by
    intro S₀ R₀ R_init M_init K₁ K₂ hK₁ hK₂ I₀ hS₀ hR₀ hR hMinit hI₀ hI₀_s hI₀_m hB1 hB2 t ht
    obtain ⟨N_eq, _, heq⟩ := viralRescaled_eulerLAS_cutoff_indep hNpop hMφ hMβ hMν hφ_meas hφ_bdd
      hβ_nn hβ_bdd hν_nn hν_bdd hT hR hS₀ hR₀ hMinit hI₀ hI₀_s hI₀_m hB1 hB2
    obtain ⟨N_bd, _, hbd⟩ := viralRescaled_eulerLAS_traj_bounds hNpop hMφ hMβ hMν hφ_meas hφ_bdd
      hβ_nn hβ_bdd hν_nn hν_bdd hT hR hS₀ hR₀ hMinit hI₀ hI₀_s hI₀_m hB1
    have := (hS_cf hK₁ (mkState3 S₀ R₀ 1) I₀ hI₀ t ht).isFiniteMeasure
    have := (hS_cf hK₂ (mkState3 S₀ R₀ 1) I₀ hI₀ t ht).isFiniteMeasure
    refine (stateDist_eq_zero_iff _ _).mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
      (stateDist_nonneg _ _))
    obtain ⟨N₁, hN₁⟩ := hS_full K₁ hK₁ (mkState3 S₀ R₀ 1) I₀ hI₀ (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := hS_full K₂ hK₂ (mkState3 S₀ R₀ 1) I₀ hI₀ (ε / 2) (half_pos hε)
    let N := max (max N₁ N₂) (max N_eq N_bd)
    have := (hbd N (by omega) t ht).2.2.2.2.2.1.isFiniteMeasure
    have h1 := hN₁ N (by omega) t ht
    have h2 := hN₂ N (by omega) t ht
    rw [← heq N (by omega) t ht] at h2
    have htri := stateDist_triangle (S_res K₁ hK₁ t (mkState3 S₀ R₀ 1) I₀)
      (eulerLASCurve N (viralRescaledG Npop β ν Mν K₁) (liftPVF1D (quantilePVF φ))
        (viralRescaledS Npop β ν Mν K₁) (mkState3 S₀ R₀ 1) I₀ t)
      (S_res K₂ hK₂ t (mkState3 S₀ R₀ 1) I₀)
    rw [stateDist_comm] at h1
    linarith
  have hS_box : ∀ {S₀ R₀ R_init M_init K : ℝ} (hK : 0 < K) {I₀ : Measure (Euc 1)},
      0 ≤ S₀ → 0 ≤ R₀ → 0 < R_init → 0 ≤ M_init →
      IsCompactFiniteMeasure I₀ → I₀.support ⊆ Metric.ball 0 R_init → I₀.real univ ≤ M_init →
      viralBoxRadius Npop Mφ Mβ Mν T R_init S₀ M_init ≤ K →
      ∀ t ∈ Icc 0 T,
        let p := S_res K hK t (mkState3 S₀ R₀ 1) I₀
        0 ≤ p.1 0 ∧ p.1 0 ≤ S₀ ∧ 0 ≤ p.1 1 ∧ 0 ≤ p.1 2 ∧ p.1 2 ≤ 1 ∧
        p.2.support ⊆ Metric.closedBall 0 (R_init + (Mφ + 1) * T + 2) ∧
        p.2.real univ ≤ M_init * Real.exp (((S₀ / Npop) * Mβ + Mν) * T) + 1 := by
    intro S₀ R₀ R_init M_init K hK I₀ hS₀ hR₀ hR hMinit hI₀ hI₀_s hI₀_m hB
    refine viralRescaled_limit_in_box hNpop hMφ hMβ hMν hφ_meas hφ_bdd hβ_nn hβ_bdd hν_nn hν_bdd
      hT hR hS₀ hR₀ hMinit hI₀ hI₀_s hI₀_m hB strictMono_id
      (fun t ht ↦ hS_cf hK (mkState3 S₀ R₀ 1) I₀ hI₀ t ht) fun t ht ↦ ?_
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := hS_full K hK (mkState3 S₀ R₀ 1) I₀ hI₀ ε hε
    exact ⟨N₀, fun N hN ↦ by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (stateDist_nonneg _ _)]; exact hN₀ N hN t ht⟩
  classical
  let R_of : Measure (Euc 1) → ℝ := fun I₀ ↦
    if h : IsCompactFiniteMeasure I₀ then h.exists_support_subset_ball.choose else 1
  let K_of : ℝ → Measure (Euc 1) → ℝ := fun S₀ I₀ ↦
    max 1 (viralBoxRadius Npop Mφ Mβ Mν T (R_of I₀) S₀ (I₀.real univ))
  have hK_of_pos : ∀ S₀ I₀, 0 < K_of S₀ I₀ := fun S₀ I₀ ↦
    lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let Ψ : ℝ → ℝ → ℝ → Measure (Euc 1) → ℝ × ℝ × Measure (Euc 1) := fun t S₀ R₀ I₀ ↦
    let p := S_res (K_of S₀ I₀) (hK_of_pos S₀ I₀) t (mkState3 S₀ R₀ 1) I₀
    (p.1 0, p.1 1, ENNReal.ofReal (Real.exp (-Mν * t)) • p.2)
  have hPsi_eq : ∀ {S₀ R₀ R_init M_init K : ℝ} (hK : 0 < K) {I₀ : Measure (Euc 1)},
      0 ≤ S₀ → 0 ≤ R₀ → 0 < R_init → 0 ≤ M_init →
      IsCompactFiniteMeasure I₀ → I₀.support ⊆ Metric.ball 0 R_init → I₀.real univ ≤ M_init →
      viralBoxRadius Npop Mφ Mβ Mν T R_init S₀ M_init ≤ K →
      ∀ t ∈ Icc 0 T,
        Ψ t S₀ R₀ I₀ =
          let p := S_res K hK t (mkState3 S₀ R₀ 1) I₀
          (p.1 0, p.1 1, ENNReal.ofReal (Real.exp (-Mν * t)) • p.2) := by
    intro S₀ R₀ R_init M_init K hK I₀ hS₀ hR₀ hR hMinit hI₀ hI₀_s hI₀_m hB t ht
    have hR0_spec := hI₀.exists_support_subset_ball.choose_spec
    have hR0_pos : 0 < R_of I₀ := by simp only [R_of, hI₀, ↓reduceDIte]; exact hR0_spec.1
    have hR0_supp : I₀.support ⊆ Metric.ball 0 (R_of I₀) := by
      simp only [R_of, hI₀, ↓reduceDIte]; exact hR0_spec.2
    let R_big := max R_init (R_of I₀); let M_big := max M_init (I₀.real univ)
    let K_big := max (max K (K_of S₀ I₀)) (viralBoxRadius Npop Mφ Mβ Mν T R_big S₀ M_big)
    have hKbig_pos : 0 < K_big := lt_of_lt_of_le hK ((le_max_left _ _).trans (le_max_left _ _))
    have hvb_mono : ∀ {Ra Rb Ma Mb : ℝ}, Ra ≤ Rb → Ma ≤ Mb →
        viralBoxRadius Npop Mφ Mβ Mν T Ra S₀ Ma ≤ viralBoxRadius Npop Mφ Mβ Mν T Rb S₀ Mb := by
      intro Ra Rb Ma Mb hRab hMab
      rw [viralBoxRadius_def, viralBoxRadius_def]
      refine max_le (le_trans (max_le (le_max_left _ _) (le_trans (by linarith) (le_max_right _ _)))
        (le_max_left _ _)) (le_trans ?_ (le_max_right _ _))
      linarith [mul_le_mul_of_nonneg_right hMab (Real.exp_pos (((S₀ / Npop) * Mβ + Mν) * T)).le]
    have h1 := hS_indep (hK_of_pos S₀ I₀) hKbig_pos hS₀ hR₀ hR0_pos measureReal_nonneg hI₀
      hR0_supp le_rfl (le_max_right _ _)
      ((hvb_mono (le_max_right _ _) (le_max_right _ _)).trans (le_max_right _ _)) t ht
    have h2 := hS_indep hK hKbig_pos hS₀ hR₀ hR hMinit hI₀ hI₀_s hI₀_m hB
      ((hvb_mono (le_max_left _ _) (le_max_left _ _)).trans (le_max_right _ _)) t ht
    dsimp only [Ψ]; rw [h1, ← h2]
  have hPsi_sol : ∀ S₀ R₀ : ℝ, ∀ I₀ : Measure (Euc 1),
      0 ≤ S₀ → 0 ≤ R₀ → IsCompactFiniteMeasure I₀ →
      (∀ t ∈ Icc 0 T,
        (S_res (K_of S₀ I₀) (hK_of_pos S₀ I₀) t (mkState3 S₀ R₀ 1) I₀).1 2 = Real.exp (-Mν * t)) ∧
      IsViralModelSolution Npop (liftPVF1D (quantilePVF φ)) β ν T S₀ R₀ I₀
        (fun t ↦ (Ψ t S₀ R₀ I₀).1) (fun t ↦ (Ψ t S₀ R₀ I₀).2.1)
        (fun t ↦ (Ψ t S₀ R₀ I₀).2.2) := by
    intro S₀ R₀ I₀ hS₀ hR₀ hI₀
    have hR0_spec := hI₀.exists_support_subset_ball.choose_spec
    have hR0_pos : 0 < R_of I₀ := by simp only [R_of, hI₀, ↓reduceDIte]; exact hR0_spec.1
    have hR0_supp : I₀.support ⊆ Metric.ball 0 (R_of I₀) := by
      simp only [R_of, hI₀, ↓reduceDIte]; exact hR0_spec.2
    have hK_ge : viralBoxRadius Npop Mφ Mβ Mν T (R_of I₀) S₀ (I₀.real univ) ≤ K_of S₀ I₀ :=
      le_max_right _ _
    have hbox := hS_box (hK_of_pos S₀ I₀) hS₀ hR₀ hR0_pos measureReal_nonneg hI₀ hR0_supp le_rfl
      hK_ge
    refine unrescale_isViralModelSolution hT hNpop hβ_cont hν_cont hβ_nn hν_bdd
      ((isLipschitzSemigroupWith_iff.mp (hS_semi (K_of S₀ I₀) (hK_of_pos S₀ I₀))).2.2.1
        (mkState3 S₀ R₀ 1) I₀ hI₀) fun t ht ↦ ?_
    obtain ⟨h0, h0S, _, h2, h21, hsupp, hmass⟩ := hbox t ht
    rw [viralBoxRadius_def] at hK_ge
    refine ⟨h0, h0S.trans ((le_max_left _ _).trans ((le_max_left _ _).trans hK_ge)), h2, h21,
      hsupp.trans (Metric.closedBall_subset_ball (by
        linarith [le_max_right S₀ (R_of I₀ + (Mφ + 1) * T + 3),
          le_max_left (max S₀ (R_of I₀ + (Mφ + 1) * T + 3))
            (I₀.real univ * Real.exp (((S₀ / Npop) * Mβ + Mν) * T) + 2)])),
      hmass.trans (by
        linarith [le_max_right (max S₀ (R_of I₀ + (Mφ + 1) * T + 3))
          (I₀.real univ * Real.exp (((S₀ / Npop) * Mβ + Mν) * T) + 2)])⟩
  have hPsi_semi : IsViralLipschitzSemigroup Npop (liftPVF1D (quantilePVF φ)) β ν T Ψ := by
    refine isViralLipschitzSemigroup_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro S₀ R₀ I₀ _ _ hI₀
      dsimp only [Ψ]
      rw [(isLipschitzSemigroupWith_iff.mp (hS_semi (K_of S₀ I₀) (hK_of_pos S₀ I₀))).1
        (mkState3 S₀ R₀ 1) I₀ hI₀]
      simp [mkState3_0, mkState3_1]
    · intro S₀ R₀ I₀ hS₀ hR₀ hI₀ t ht
      have hR0_spec := hI₀.exists_support_subset_ball.choose_spec
      have hR0_pos : 0 < R_of I₀ := by simp only [R_of, hI₀, ↓reduceDIte]; exact hR0_spec.1
      have hR0_supp : I₀.support ⊆ Metric.ball 0 (R_of I₀) := by
        simp only [R_of, hI₀, ↓reduceDIte]; exact hR0_spec.2
      have hbox := hS_box (hK_of_pos S₀ I₀) hS₀ hR₀ hR0_pos measureReal_nonneg hI₀ hR0_supp le_rfl
        (le_max_right _ _) t ht
      exact ⟨hbox.1, hbox.2.2.1, isCompactFiniteMeasure_smul
        (hS_cf (hK_of_pos S₀ I₀) (mkState3 S₀ R₀ 1) I₀ hI₀ t ht) ENNReal.ofReal_ne_top⟩
    · intro S₀ R₀ I₀ hS₀ hR₀ hI₀ t₁ ht₁ t₂ ht₂ ht12
      obtain ⟨R_init, hR_init_pos, hI₀_s⟩ := hI₀.exists_support_subset_ball
      let c := Real.exp (-Mν * t₂)
      have hc_pos : 0 < c := Real.exp_pos _
      have hc_le : c ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht₂.1])
      have hR1_pos : 0 < R_init + (Mφ + 1) * T + 3 := by positivity
      let M₁ := I₀.real univ * Real.exp (((S₀ / Npop) * Mβ + Mν) * T) + 1
      have hM₁_nn : 0 ≤ M₁ := by positivity
      let K := max (max 1 (viralBoxRadius Npop Mφ Mβ Mν T R_init S₀ (I₀.real univ)))
        (viralBoxRadius Npop Mφ Mβ Mν T (R_init + (Mφ + 1) * T + 3) S₀ M₁ + c⁻¹)
      have hK_pos : 0 < K :=
        lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans (le_max_left _ _))
      have hK_B0 : viralBoxRadius Npop Mφ Mβ Mν T R_init S₀ (I₀.real univ) ≤ K :=
        (le_max_right _ _).trans (le_max_left _ _)
      have hK_B1 : viralBoxRadius Npop Mφ Mβ Mν T (R_init + (Mφ + 1) * T + 3) S₀ M₁ + c⁻¹ ≤ K :=
        le_max_right _ _
      have hp2_box := hS_box hK_pos hS₀ hR₀ hR_init_pos measureReal_nonneg hI₀ hI₀_s le_rfl hK_B0
        t₂ ht₂
      let p₂ := S_res K hK_pos t₂ (mkState3 S₀ R₀ 1) I₀
      have hp2_cf : IsCompactFiniteMeasure p₂.2 := hS_cf hK_pos (mkState3 S₀ R₀ 1) I₀ hI₀ t₂ ht₂
      have hp2_S0 : 0 ≤ p₂.1 0 := hp2_box.1
      have hp2_S_le : p₂.1 0 ≤ S₀ := hp2_box.2.1
      have hp2_R0 : 0 ≤ p₂.1 1 := hp2_box.2.2.1
      have hp2_z : p₂.1 2 = c := by
        have hz_k := (hPsi_sol S₀ R₀ I₀ hS₀ hR₀ hI₀).1 t₂ ht₂
        have hR0_s' : I₀.support ⊆ Metric.ball 0 (R_of I₀) := by
          simp only [R_of, hI₀, ↓reduceDIte]; exact hI₀.exists_support_subset_ball.choose_spec.2
        have hR0_p' : 0 < R_of I₀ := by
          simp only [R_of, hI₀, ↓reduceDIte]; exact hI₀.exists_support_subset_ball.choose_spec.1
        let R_b := max R_init (R_of I₀)
        let K_b := max (max K (K_of S₀ I₀)) (viralBoxRadius Npop Mφ Mβ Mν T R_b S₀ (I₀.real univ))
        have hKb_pos : 0 < K_b := lt_of_lt_of_le hK_pos ((le_max_left _ _).trans (le_max_left _ _))
        have hvb_R : ∀ {Ra Rb : ℝ}, Ra ≤ Rb →
            viralBoxRadius Npop Mφ Mβ Mν T Ra S₀ (I₀.real univ) ≤
              viralBoxRadius Npop Mφ Mβ Mν T Rb S₀ (I₀.real univ) := fun {Ra Rb} hRab ↦ by
          rw [viralBoxRadius_def, viralBoxRadius_def]
          exact max_le (le_trans (max_le (le_max_left _ _)
            (le_trans (by linarith) (le_max_right _ _))) (le_max_left _ _)) (le_max_right _ _)
        have h1 := hS_indep (hK_of_pos S₀ I₀) hKb_pos hS₀ hR₀ hR0_p' measureReal_nonneg hI₀
          hR0_s' le_rfl (le_max_right _ _)
          ((hvb_R (le_max_right _ _)).trans (le_max_right _ _)) t₂ ht₂
        have h2 := hS_indep hK_pos hKb_pos hS₀ hR₀ hR_init_pos measureReal_nonneg hI₀ hI₀_s le_rfl
          hK_B0 ((hvb_R (le_max_left _ _)).trans (le_max_right _ _)) t₂ ht₂
        have hp_eq : p₂ = S_res (K_of S₀ I₀) (hK_of_pos S₀ I₀) t₂ (mkState3 S₀ R₀ 1) I₀ :=
          h2.trans h1.symm
        rw [hp_eq]; exact hz_k
      have hp2_vec : p₂.1 = mkState3 (p₂.1 0) (p₂.1 1) c := by
        rw [← hp2_z]; exact (mkState3_eta p₂.1).symm
      have hK_B1' : viralBoxRadius Npop Mφ Mβ Mν T (R_init + (Mφ + 1) * T + 3) (p₂.1 0) M₁ + c⁻¹ ≤
        K := by
        refine le_trans ?_ hK_B1
        have hvb_S : viralBoxRadius Npop Mφ Mβ Mν T (R_init + (Mφ + 1) * T + 3) (p₂.1 0) M₁ ≤
            viralBoxRadius Npop Mφ Mβ Mν T (R_init + (Mφ + 1) * T + 3) S₀ M₁ := by
          rw [viralBoxRadius_def, viralBoxRadius_def]
          refine max_le (le_trans (max_le (hp2_S_le.trans (le_max_left _ _)) (le_max_right _ _))
            (le_max_left _ _)) (le_trans ?_ (le_max_right _ _))
          have hexp : Real.exp (((p₂.1 0 / Npop) * Mβ + Mν) * T) ≤
              Real.exp (((S₀ / Npop) * Mβ + Mν) * T) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
              (add_le_add (mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right hp2_S_le hNpop.le) hMβ) le_rfl) hT.le)
          linarith [mul_le_mul_of_nonneg_left hexp hM₁_nn]
        linarith
      have hK_B1_noinv : viralBoxRadius Npop Mφ Mβ Mν T (R_init + (Mφ + 1) * T + 3) (p₂.1 0) M₁ ≤
          K := by linarith [hK_B1', inv_pos.mpr hc_pos]
      have hJ2_s : p₂.2.support ⊆ Metric.ball 0 (R_init + (Mφ + 1) * T + 3) :=
        hp2_box.2.2.2.2.2.1.trans (Metric.closedBall_subset_ball (by linarith))
      have hJ2_m : p₂.2.real univ ≤ M₁ := hp2_box.2.2.2.2.2.2
      obtain ⟨N_sc, _, hsc⟩ := viralRescaled_eulerLAS_scale_invar hNpop hMφ hLφ hMβ hLβ hMν hLν
        hφ_meas hφ_bdd hφ_lip hβ_nn hβ_bdd hβ_lip hν_nn hν_bdd hν_lip hT hR1_pos hp2_S0 hp2_R0
        hM₁_nn hc_pos hc_le hp2_cf hJ2_s hJ2_m hK_B1'
      let I₂ := ENNReal.ofReal c • p₂.2
      have hI₂_cf : IsCompactFiniteMeasure I₂ :=
        isCompactFiniteMeasure_smul hp2_cf ENNReal.ofReal_ne_top
      have hI₂_s : I₂.support ⊆ Metric.ball 0 (R_init + (Mφ + 1) * T + 3) :=
        (Measure.support_smul_measure (ENNReal.ofReal c) p₂.2
          (ENNReal.ofReal_pos.mpr hc_pos).ne').le.trans hJ2_s
      have hI₂_m : I₂.real univ ≤ M₁ := by
        have := hp2_cf.isFiniteMeasure; dsimp only [I₂, Measure.real]
        rw [smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_pos.le]
        exact (mul_le_of_le_one_left ENNReal.toReal_nonneg hc_le).trans hJ2_m
      let qA := S_res K hK_pos t₁ (mkState3 (p₂.1 0) (p₂.1 1) c) p₂.2
      let qB := S_res K hK_pos t₁ (mkState3 (p₂.1 0) (p₂.1 1) 1) I₂
      have hqA_eq : qA = (mkState3 (qB.1 0) (qB.1 1) (c * qB.1 2), ENNReal.ofReal c⁻¹ • qB.2) := by
        have hqA_cf := hS_cf hK_pos (mkState3 (p₂.1 0) (p₂.1 1) c) p₂.2 hp2_cf t₁ ht₁
        have hqB_cf := hS_cf hK_pos (mkState3 (p₂.1 0) (p₂.1 1) 1) I₂ hI₂_cf t₁ ht₁
        have := hqA_cf.isFiniteMeasure
        have := (isCompactFiniteMeasure_smul hqB_cf (c := ENNReal.ofReal c⁻¹)
          ENNReal.ofReal_ne_top).isFiniteMeasure
        refine (stateDist_eq_zero_iff _ _).mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
          (stateDist_nonneg _ _))
        obtain ⟨N_A, hN_A⟩ := hS_full K hK_pos (mkState3 (p₂.1 0) (p₂.1 1) c) p₂.2 hp2_cf
          (ε / 2) (half_pos hε)
        obtain ⟨N_B, hN_B⟩ := hS_full K hK_pos (mkState3 (p₂.1 0) (p₂.1 1) 1) I₂ hI₂_cf
          (c * (ε / 2)) (mul_pos hc_pos (half_pos hε))
        obtain ⟨N_bdB, _, hbdB⟩ := viralRescaled_eulerLAS_traj_bounds hNpop hMφ hMβ hMν hφ_meas
          hφ_bdd hβ_nn hβ_bdd hν_nn hν_bdd hT hR1_pos hp2_S0 hp2_R0 hM₁_nn hI₂_cf hI₂_s hI₂_m
          hK_B1_noinv
        let N := max (max N_A N_B) (max N_sc N_bdB)
        let pAN := eulerLASCurve N (viralRescaledG Npop β ν Mν K) (liftPVF1D (quantilePVF φ))
          (viralRescaledS Npop β ν Mν K) (mkState3 (p₂.1 0) (p₂.1 1) c) p₂.2 t₁
        let pBN := eulerLASCurve N (viralRescaledG Npop β ν Mν K) (liftPVF1D (quantilePVF φ))
          (viralRescaledS Npop β ν Mν K) (mkState3 (p₂.1 0) (p₂.1 1) 1) I₂ t₁
        have hpBN_cf := (hbdB N (by omega) t₁ ht₁).2.2.2.2.2.1
        have hpAN_eq : pAN = (mkState3 (pBN.1 0) (pBN.1 1) (c * pBN.1 2),
            ENNReal.ofReal c⁻¹ • pBN.2) := hsc N (by omega) t₁ ht₁
        have : IsFiniteMeasure pAN.2 := by
          rw [hpAN_eq]
          exact (isCompactFiniteMeasure_smul hpBN_cf ENNReal.ofReal_ne_top).isFiniteMeasure
        have h1 : stateDist pAN qA < ε / 2 := hN_A N (by omega) t₁ ht₁
        have h2 : stateDist pAN
            (mkState3 (qB.1 0) (qB.1 1) (c * qB.1 2), ENNReal.ofReal c⁻¹ • qB.2) < ε / 2 := by
          rw [hpAN_eq]
          have := hpBN_cf.isFiniteMeasure; have := hqB_cf.isFiniteMeasure
          have hlt := hN_B N (by omega) t₁ ht₁
          have hle := stateDist_scale_le hc_pos hc_le pBN qB
          have hmul : c⁻¹ * (c * (ε / 2)) = ε / 2 := by field_simp [hc_pos.ne']
          linarith [mul_lt_mul_of_pos_left hlt (inv_pos.mpr hc_pos)]
        have htri := stateDist_triangle qA pAN
          (mkState3 (qB.1 0) (qB.1 1) (c * qB.1 2), ENNReal.ofReal c⁻¹ • qB.2)
        rw [stateDist_comm qA pAN] at htri; linarith
      have hPsi_2 := hPsi_eq hK_pos hS₀ hR₀ hR_init_pos measureReal_nonneg hI₀ hI₀_s le_rfl hK_B0
        t₂ ht₂
      have hPsi_12 := hPsi_eq hK_pos hS₀ hR₀ hR_init_pos measureReal_nonneg hI₀ hI₀_s le_rfl hK_B0
        (t₁ + t₂) ⟨add_nonneg ht₁.1 ht₂.1, ht12⟩
      have hPsi_1 := hPsi_eq hK_pos hp2_S0 hp2_R0 hR1_pos hM₁_nn hI₂_cf hI₂_s hI₂_m hK_B1_noinv
        t₁ ht₁
      have hsemi_K := (isLipschitzSemigroupWith_iff.mp (hS_semi K hK_pos)).2.1
        (mkState3 S₀ R₀ 1) I₀ hI₀ t₁ ht₁ t₂ ht₂ ht12
      rw [hPsi_2, hPsi_12]
      dsimp only
      change Ψ t₁ (p₂.1 0) (p₂.1 1) I₂ = _
      rw [hPsi_1]
      have hqA_12 : S_res K hK_pos (t₁ + t₂) (mkState3 S₀ R₀ 1) I₀ = qA := by
        rw [← hsemi_K]; dsimp only [qA, p₂]; rw [← hp2_vec]
      rw [hqA_12, hqA_eq]
      refine Prod.ext (by simp only [mkState3_0]; rfl)
        (Prod.ext (by simp only [mkState3_1]; rfl) ?_)
      dsimp only
      rw [smul_smul, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        show Real.exp (-Mν * (t₁ + t₂)) * c⁻¹ = Real.exp (-Mν * t₁) by
          dsimp only [c]; rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring]
    · intro S₀ R₀ I₀ hS₀ hR₀ hI₀; exact (hPsi_sol S₀ R₀ I₀ hS₀ hR₀ hI₀).2
    · intro R hR M hM
      let K := max 1 (viralBoxRadius Npop Mφ Mβ Mν T R M M)
      have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      obtain ⟨C_K, hCK_pos, hCK⟩ := (isLipschitzSemigroupWith_iff.mp
        (hS_semi K hK_pos)).2.2.2 R hR (2 * M + 2) (by positivity)
      let C := max (max C_K (C_K + Mν * K)) (max (R + (Mφ + 1) * T + 3) (K + 1))
      refine ⟨C, lt_of_lt_of_le hCK_pos ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
      intro S₁ R₁ S₂ R₂ I₁ I₂ hS₁ hS₁M hR₁ hR₁M hS₂ hS₂M hR₂ hR₂M hI₁ hI₂ hI₁_s hI₂_s hIm
        t₁ ht₁ t₂ ht₂
      have hI₁_m : I₁.real univ ≤ M := by linarith [measureReal_nonneg (μ := I₂) (s := univ)]
      have hI₂_m : I₂.real univ ≤ M := by linarith [measureReal_nonneg (μ := I₁) (s := univ)]
      have hvb_le : ∀ {S : ℝ}, S ≤ M → viralBoxRadius Npop Mφ Mβ Mν T R S M ≤ K := fun {S} hSM ↦ by
        refine le_trans ?_ (le_max_right _ _)
        rw [viralBoxRadius_def, viralBoxRadius_def]
        refine max_le (le_trans (max_le (hSM.trans (le_max_left _ _)) (le_max_right _ _))
          (le_max_left _ _)) (le_trans ?_ (le_max_right _ _))
        have hexp : Real.exp (((S / Npop) * Mβ + Mν) * T) ≤
            Real.exp (((M / Npop) * Mβ + Mν) * T) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
            (add_le_add (mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right hSM hNpop.le) hMβ) le_rfl) hT.le)
        linarith [mul_le_mul_of_nonneg_left hexp hM.le]
      have hPsi1_1 := hPsi_eq hK_pos hS₁ hR₁ hR hM.le hI₁ hI₁_s hI₁_m (hvb_le hS₁M) t₁ ht₁
      have hPsi1_2 := hPsi_eq hK_pos hS₁ hR₁ hR hM.le hI₁ hI₁_s hI₁_m (hvb_le hS₁M) t₂ ht₂
      have hPsi2_1 := hPsi_eq hK_pos hS₂ hR₂ hR hM.le hI₂ hI₂_s hI₂_m (hvb_le hS₂M) t₁ ht₁
      have hx1_bd : ‖mkState3 S₁ R₁ 1‖ ≤ 2 * M + 2 :=
        (norm_mkState3_le S₁ R₁ 1).trans (by
          rw [abs_of_nonneg hS₁, abs_of_nonneg hR₁, abs_of_nonneg zero_le_one]; linarith)
      have hx2_bd : ‖mkState3 S₂ R₂ 1‖ ≤ 2 * M + 2 :=
        (norm_mkState3_le S₂ R₂ 1).trans (by
          rw [abs_of_nonneg hS₂, abs_of_nonneg hR₂, abs_of_nonneg zero_le_one]; linarith)
      have hCK_12 := hCK (mkState3 S₁ R₁ 1) (mkState3 S₂ R₂ 1) I₁ I₂ hI₁ hI₂ hx1_bd hx2_bd
        hI₁_s hI₂_s (by linarith) t₁ ht₁ t₂ ht₂
      have hbox1 := hS_box hK_pos hS₁ hR₁ hR hM.le hI₁ hI₁_s hI₁_m (hvb_le hS₁M) t₁ ht₁
      have hbox2 := hS_box hK_pos hS₁ hR₁ hR hM.le hI₁ hI₁_s hI₁_m (hvb_le hS₁M) t₂ ht₂
      have hCK_le_C : C_K ≤ C := (le_max_left _ _).trans (le_max_left _ _)
      have hCt_le_C : C_K + Mν * K ≤ C := (le_max_right _ _).trans (le_max_left _ _)
      have hR_le_C : R + (Mφ + 1) * T + 3 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
      have hK_le_C : K + 1 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
      have hJ1_m_le_K : (S_res K hK_pos t₁ (mkState3 S₁ R₁ 1) I₁).2.real univ ≤ K := by
        have hB := hvb_le hS₁M; rw [viralBoxRadius_def] at hB
        linarith [hbox1.2.2.2.2.2.2,
          le_max_right (max S₁ (R + (Mφ + 1) * T + 3))
            (M * Real.exp (((S₁ / Npop) * Mβ + Mν) * T) + 2)]
      have hJ2_m_le_K : (S_res K hK_pos t₂ (mkState3 S₁ R₁ 1) I₁).2.real univ ≤ K := by
        have hB := hvb_le hS₁M; rw [viralBoxRadius_def] at hB
        linarith [hbox2.2.2.2.2.2.2,
          le_max_right (max S₁ (R + (Mφ + 1) * T + 3))
            (M * Real.exp (((S₁ / Npop) * Mβ + Mν) * T) + 2)]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hPsi1_1]; exact (norm_mkState2_le_euc3 _).trans (hCK_12.1.trans hCK_le_C)
      · rw [hPsi1_1]; dsimp only
        rw [Measure.support_smul_measure _ _ (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne']
        exact hbox1.2.2.2.2.2.1.trans (Metric.closedBall_subset_ball (by linarith))
      · rw [hPsi1_1]; dsimp only [Measure.real]
        rw [smul_apply, smul_eq_mul, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (Real.exp_pos _).le]
        have he_le : Real.exp (-Mν * t₁) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht₁.1])
        exact (mul_le_of_le_one_left ENNReal.toReal_nonneg he_le).trans
          (hJ1_m_le_K.trans (by linarith))
      · rw [hPsi1_1, hPsi2_1]
        have := (hS_cf hK_pos (mkState3 S₁ R₁ 1) I₁ hI₁ t₁ ht₁).isFiniteMeasure
        have := (hS_cf hK_pos (mkState3 S₂ R₂ 1) I₂ hI₂ t₁ ht₁).isFiniteMeasure
        have h1 := viralStateDist_unrescale_le hMν ht₁.1
          (S_res K hK_pos t₁ (mkState3 S₁ R₁ 1) I₁) (S_res K hK_pos t₁ (mkState3 S₂ R₂ 1) I₂)
        have h2 : stateDist (S_res K hK_pos t₁ (mkState3 S₁ R₁ 1) I₁)
            (S_res K hK_pos t₁ (mkState3 S₂ R₂ 1) I₂) ≤
            Real.exp (C_K * t₁) * viralStateDist (S₁, R₁, I₁) (S₂, R₂, I₂) := by
          rw [stateDist_def, viralStateDist_def, ← norm_mkState3_sub_eq_mkState2 S₁ R₁ S₂ R₂ 1]
          exact hCK_12.2.2.1
        have h3 : Real.exp (C_K * t₁) ≤ Real.exp (C * t₁) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hCK_le_C ht₁.1)
        exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right h3 (viralStateDist_nonneg _ _)))
      · rw [hPsi1_1, hPsi1_2, viralStateDist_def]
        set p₁ := S_res K hK_pos t₁ (mkState3 S₁ R₁ 1) I₁
        set p₂ := S_res K hK_pos t₂ (mkState3 S₁ R₁ 1) I₁
        have hp1_cf := hS_cf hK_pos (mkState3 S₁ R₁ 1) I₁ hI₁ t₁ ht₁
        have hp2_cf := hS_cf hK_pos (mkState3 S₁ R₁ 1) I₁ hI₁ t₂ ht₂
        have := hp1_cf.isFiniteMeasure; have := hp2_cf.isFiniteMeasure
        have := (isCompactFiniteMeasure_smul hp1_cf (c := ENNReal.ofReal (Real.exp (-Mν * t₁)))
          ENNReal.ofReal_ne_top).isFiniteMeasure
        have := (isCompactFiniteMeasure_smul hp2_cf (c := ENNReal.ofReal (Real.exp (-Mν * t₁)))
          ENNReal.ofReal_ne_top).isFiniteMeasure
        have := (isCompactFiniteMeasure_smul hp2_cf (c := ENNReal.ofReal (Real.exp (-Mν * t₂)))
          ENNReal.ofReal_ne_top).isFiniteMeasure
        have htri := gWassDist_triangle continuous_edist.measurable
          (ENNReal.ofReal (Real.exp (-Mν * t₁)) • p₁.2)
          (ENNReal.ofReal (Real.exp (-Mν * t₁)) • p₂.2)
          (ENNReal.ofReal (Real.exp (-Mν * t₂)) • p₂.2)
        have hpart1 : gWassDist (ENNReal.ofReal (Real.exp (-Mν * t₁)) • p₁.2)
            (ENNReal.ofReal (Real.exp (-Mν * t₁)) • p₂.2) ≤ gWassDist p₁.2 p₂.2 := by
          rw [gWassDist_smul_ofReal (Real.exp_pos _).le]
          exact mul_le_of_le_one_left (gWassDist_nonneg _ _)
            (Real.exp_le_one_iff.mpr (by nlinarith [ht₁.1]))
        have hpart2 : gWassDist (ENNReal.ofReal (Real.exp (-Mν * t₁)) • p₂.2)
            (ENNReal.ofReal (Real.exp (-Mν * t₂)) • p₂.2) ≤ Mν * K * |t₁ - t₂| := by
          calc gWassDist (ENNReal.ofReal (Real.exp (-Mν * t₁)) • p₂.2)
                (ENNReal.ofReal (Real.exp (-Mν * t₂)) • p₂.2)
              ≤ |Real.exp (-Mν * t₁) - Real.exp (-Mν * t₂)| * p₂.2.real univ :=
                gWassDist_smul_ofReal_self_le (Real.exp_pos _).le (Real.exp_pos _).le p₂.2
            _ ≤ (Mν * |t₁ - t₂|) * K :=
                mul_le_mul (abs_exp_neg_mul_sub_le hMν ht₁.1 ht₂.1) hJ2_m_le_K
                  measureReal_nonneg (mul_nonneg hMν (abs_nonneg _))
            _ = Mν * K * |t₁ - t₂| := by ring
        have hnorm := norm_mkState2_sub_le_euc3 p₁.1 p₂.1
        have hLip := hCK_12.2.2.2
        have hC_mul : (C_K + Mν * K) * |t₁ - t₂| ≤ C * |t₁ - t₂| :=
          mul_le_mul_of_nonneg_right hCt_le_C (abs_nonneg _)
        linarith
  refine ⟨Ψ, hPsi_semi, ?_, ?_⟩
  · intro S₀ R₀ I₀ hS₀ hR₀ hI₀ t ht
    obtain ⟨R_s, hRs, hI₀_s⟩ := hI₀.exists_support_subset_ball
    let M_s := max (max S₀ R₀) (2 * I₀.real univ) + 1
    obtain ⟨C_s, hCs, hbd_s⟩ := (isViralLipschitzSemigroup_iff.mp hPsi_semi).2.2.2.2
      R_s hRs M_s (by positivity)
    have hsupp_unif : ∃ R_supp > (0 : ℝ), ∀ τ ∈ Icc 0 T,
        (Ψ τ S₀ R₀ I₀).2.2.support ⊆ Metric.ball 0 R_supp :=
      ⟨C_s, hCs, fun τ hτ ↦ (hbd_s S₀ R₀ S₀ R₀ I₀ I₀ hS₀
        (by dsimp only [M_s]; linarith [le_max_left (max S₀ R₀) (2 * I₀.real univ),
          le_max_left S₀ R₀])
        hR₀
        (by dsimp only [M_s]; linarith [le_max_left (max S₀ R₀) (2 * I₀.real univ),
          le_max_right S₀ R₀])
        hS₀
        (by dsimp only [M_s]; linarith [le_max_left (max S₀ R₀) (2 * I₀.real univ),
          le_max_left S₀ R₀])
        hR₀
        (by dsimp only [M_s]; linarith [le_max_left (max S₀ R₀) (2 * I₀.real univ),
          le_max_right S₀ R₀])
        hI₀ hI₀ hI₀_s hI₀_s
        (by dsimp only [M_s]; linarith [le_max_right (max S₀ R₀) (2 * I₀.real univ)])
        τ hτ τ hτ).2.1⟩
    exact lemma_4_2_mass_conservation (isPVF_quantilePVF hφ_meas hφ_bdd) hβ_cont hν_cont
      (fun α ↦ abs_le.mpr ⟨by linarith [hβ_nn α], hβ_bdd α⟩)
      (fun α ↦ abs_le.mpr ⟨by linarith [hν_nn α], hν_bdd α⟩) hT
      (hPsi_sol S₀ R₀ I₀ hS₀ hR₀ hI₀).2 hsupp_unif t ht
  · intro S₀ R₀ R_init M_init K I₀ hS₀ hR₀ hR hMinit hI₀ hI₀_s hI₀_m hK
    have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hK)
    have hK_B : viralBoxRadius Npop Mφ Mβ Mν T R_init S₀ M_init ≤ K :=
      (le_max_right _ _).trans hK
    obtain ⟨N_bd, _, hbd⟩ := viralRescaled_eulerLAS_traj_bounds hNpop hMφ hMβ hMν hφ_meas hφ_bdd
      hβ_nn hβ_bdd hν_nn hν_bdd hT hR hS₀ hR₀ hMinit hI₀ hI₀_s hI₀_m hK_B
    have hconv : ∀ ε > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ t ∈ Icc 0 T,
        viralStateDist (viralEulerLASCurve N Npop Mν K φ β ν S₀ R₀ I₀ t) (Ψ t S₀ R₀ I₀) < ε := by
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := hS_full K hK_pos (mkState3 S₀ R₀ 1) I₀ hI₀ ε hε
      refine ⟨max N₀ N_bd, fun N hN t ht ↦ ?_⟩
      have := (hbd N (by omega) t ht).2.2.2.2.2.1.isFiniteMeasure
      have := (hS_cf hK_pos (mkState3 S₀ R₀ 1) I₀ hI₀ t ht).isFiniteMeasure
      rw [viralEulerLASCurve_def, hPsi_eq hK_pos hS₀ hR₀ hR hMinit hI₀ hI₀_s hI₀_m hK_B t ht]
      exact (viralStateDist_unrescale_le hMν ht.1 _ _).trans_lt (hN₀ N (by omega) t ht)
    have hfin_eul : ∀ N ≥ N_bd, ∀ t ∈ Icc 0 T,
        IsFiniteMeasure (viralEulerLASCurve N Npop Mν K φ β ν S₀ R₀ I₀ t).2.2 := fun N hN t ht ↦ by
      rw [viralEulerLASCurve_def]
      exact (isCompactFiniteMeasure_smul (hbd N hN t ht).2.2.2.2.2.1
        ENNReal.ofReal_ne_top).isFiniteMeasure
    refine ⟨hconv, fun ε hε ↦ ?_, fun u hu ⟨sub, hsub, htend⟩ t ht ↦ ?_⟩
    · obtain ⟨N₁, hN₁⟩ := hconv (ε / 2) (half_pos hε)
      refine ⟨max N₁ N_bd, fun n₁ hn₁ n₂ hn₂ t ht ↦ ?_⟩
      have := hfin_eul n₁ (by omega) t ht
      have := hfin_eul n₂ (by omega) t ht
      have := ((isViralLipschitzSemigroup_iff.mp hPsi_semi).2.1 S₀ R₀ I₀ hS₀ hR₀ hI₀ t
        ht).2.2.isFiniteMeasure
      have htri := viralStateDist_triangle
        (viralEulerLASCurve n₁ Npop Mν K φ β ν S₀ R₀ I₀ t) (Ψ t S₀ R₀ I₀)
        (viralEulerLASCurve n₂ Npop Mν K φ β ν S₀ R₀ I₀ t)
      rw [viralStateDist_comm (Ψ t S₀ R₀ I₀)] at htri
      linarith [hN₁ n₁ (by omega) t ht, hN₁ n₂ (by omega) t ht]
    · have := (hu t ht).isFiniteMeasure
      have := ((isViralLipschitzSemigroup_iff.mp hPsi_semi).2.1 S₀ R₀ I₀ hS₀ hR₀ hI₀ t
        ht).2.2.isFiniteMeasure
      refine (viralStateDist_eq_zero_iff (u t) (Ψ t S₀ R₀ I₀)).mp (le_antisymm
        (le_of_forall_pos_le_add fun ε hε ↦ ?_) (viralStateDist_nonneg _ _))
      obtain ⟨N₁, hN₁⟩ := hconv (ε / 2) (half_pos hε)
      obtain ⟨K₁, hK₁⟩ := (Metric.tendsto_atTop.mp (htend t ht)) (ε / 2) (half_pos hε)
      let k := max K₁ (max N₁ N_bd)
      have hsub_ge : k ≤ sub k := hsub.id_le k
      have := hfin_eul (sub k) (by omega) t ht
      have h1 : viralStateDist (viralEulerLASCurve (sub k) Npop Mν K φ β ν S₀ R₀ I₀ t) (u t) <
          ε / 2 := by
        simpa [Real.dist_eq, abs_of_nonneg (viralStateDist_nonneg _ _)] using hK₁ k (by omega)
      have h2 := hN₁ (sub k) (by omega) t ht
      have htri := viralStateDist_triangle (u t)
        (viralEulerLASCurve (sub k) Npop Mν K φ β ν S₀ R₀ I₀ t) (Ψ t S₀ R₀ I₀)
      rw [viralStateDist_comm (u t)
        (viralEulerLASCurve (sub k) Npop Mν K φ β ν S₀ R₀ I₀ t)] at htri
      linarith

/-! ### 4. Joint-Hypothesis Non-Vacuity Witness -/

/-- Non-degenerate joint-hypothesis non-vacuity witness for `proposition_4_1`: `N = 1`, `T = 1`,
`φ(u) = u`, `β ≡ 1`, `ν ≡ 1`, `S₀ = 1 / 2`, `R₀ = 0`, `I₀ = (1 / 2) • δ_0` satisfy all standing
hypotheses and yield a viral Lipschitz semigroup conserving total population `S + |I| + R = 1`. -/
theorem proposition_4_1_nonvacuity :
    ∃ Ψ : ℝ → ℝ → ℝ → Measure (Euc 1) → ℝ × ℝ × Measure (Euc 1),
      IsViralLipschitzSemigroup 1 (liftPVF1D (quantilePVF id)) (fun _ ↦ 1) (fun _ ↦ 1) 1 Ψ ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        let I₀ : Measure (Euc 1) := ENNReal.ofReal (1 / 2) • Measure.dirac 0
        (Ψ t (1 / 2) 0 I₀).1 + (Ψ t (1 / 2) 0 I₀).2.2.real univ + (Ψ t (1 / 2) 0 I₀).2.1 = 1 := by
  obtain ⟨Ψ, hΨ, hcons, _⟩ := proposition_4_1 (Npop := 1) (T := 1) (Mφ := 1) (Lφ := 1)
    (Mβ := 1) (Lβ := 0) (Mν := 1) (Lν := 0) (φ := id) (β := fun _ ↦ 1) (ν := fun _ ↦ 1)
    zero_lt_one zero_lt_one zero_le_one zero_le_one zero_le_one le_rfl zero_le_one le_rfl
    (fun _ _ _ _ h ↦ h) measurable_id
    (fun u hu ↦ by rw [id, abs_of_pos hu.1]; exact hu.2.le)
    (fun u _ v _ ↦ by simp)
    (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl) (fun _ _ ↦ by simp)
    (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl) (fun _ _ ↦ by simp)
  refine ⟨Ψ, hΨ, fun t ht ↦ ?_⟩
  let I₀ : Measure (Euc 1) := ENNReal.ofReal (1 / 2) • Measure.dirac 0
  have hI₀_cf : IsCompactFiniteMeasure I₀ :=
    isCompactFiniteMeasure_smul (isCompactFiniteMeasure_dirac (0 : Euc 1)) ENNReal.ofReal_ne_top
  have hmass : I₀.real univ = 1 / 2 := by
    dsimp only [I₀, Measure.real]
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ,
      Pi.one_apply, mul_one, ENNReal.toReal_ofReal (by norm_num)]
  have hc := hcons (1 / 2) 0 I₀ (by norm_num) le_rfl hI₀_cf t ht
  linarith

end

end

end Papers.arxiv_2203_14515
