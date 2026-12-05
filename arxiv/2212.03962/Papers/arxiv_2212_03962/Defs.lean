module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Erin George, Yotam Yaniv, Deanna Needell, "Multi-Randomized Kaczmarz for Latent Class
Regression", arXiv:2212.03962v1 (2022-12-07), https://arxiv.org/abs/2212.03962. Original paper
copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.KaczmarzSequence.Basic
public import PaperLib.NumericalAnalysis.LinearAlgebra.KaczmarzSequence.Contraction
public import TauCeti.Probability.Process.MarkovChain
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Basic.Real.Sign

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Topology.Order.Lattice

/-!
# Multi-Randomized Kaczmarz (MRK): Definitions, Markov Kernel, and Path Law

Formalizes the core definitions and stochastic transition kernel of the Multi-Randomized Kaczmarz
(MRK) algorithm for latent class linear regression from Erin George, Yotam Yaniv, and Deanna
Needell, *"Multi-Randomized Kaczmarz for Latent Class Regression"* (`arXiv:2212.03962`,
`AsilomarArxivVersion.tex`):

- State space `MRKState n d := Fin (n + 1) → EuclideanSpace ℝ (Fin d)` of `(n + 1)` regressors in
  `ℝ^d`.
- Class membership (`IsInClass`, Definition 1), multi-system consistency
  (`IsConsistentMultiSystem`), and uniqueness up to relabeling (`IsUniqueUpToRelabeling`,
  Assumption 1).
- Single-step MRK coefficients (`mrkCoeff`), normalized hyperplane residuals (`mrkResidual`),
  deterministic minimal-magnitude selector (`mrkSelectMin`), and update rule (`mrkUpdate`)
  (Algorithm 1).
- Swap sampling distribution (`swapChoicePMF`), one-step transition law (`mrkStepPMF`), Markov
  transition kernel (`mrkKernel`), and canonical trajectory law (`mrkPathLaw`).
- Squared-error functionals (`mrkSqError`, `mrkPermSqError`), maximal minimal-residual functional
  (`mrkMinStepNorm`), and finite-trace reachability invariant (`mrkTrace`, `mrkReachable`) with
  uniform norm boundedness and path-space integrability.

## Main declarations

- `Papers.arxiv_2212_03962.MRKState`, `Papers.arxiv_2212_03962.IsInClass`,
  `Papers.arxiv_2212_03962.IsConsistentMultiSystem`,
  `Papers.arxiv_2212_03962.IsUniqueUpToRelabeling`
- `Papers.arxiv_2212_03962.mrkCoeff`, `Papers.arxiv_2212_03962.mrkResidual`,
  `Papers.arxiv_2212_03962.mrkSelectMin`, `Papers.arxiv_2212_03962.mrkUpdate`
- `Papers.arxiv_2212_03962.swapChoicePMF`, `Papers.arxiv_2212_03962.mrkStepPMF`,
  `Papers.arxiv_2212_03962.mrkKernel`, `Papers.arxiv_2212_03962.mrkPathLaw`
- `Papers.arxiv_2212_03962.mrkSqError`, `Papers.arxiv_2212_03962.mrkPermSqError`,
  `Papers.arxiv_2212_03962.mrkMinStepNorm`, `Papers.arxiv_2212_03962.mrkTrace`,
  `Papers.arxiv_2212_03962.mrkReachable`

## Source correspondence

- `AsilomarArxivVersion.tex`:
  - Definition 1 (`Class`): `IsInClass`, `IsConsistentMultiSystem`.
  - Assumption 1 (`asm:unique`): `IsUniqueUpToRelabeling`.
  - Algorithm 1 (`alg:mrk`): `mrkCoeff`, `mrkSelectMin`, `swapChoicePMF`, `mrkUpdate`,
    `mrkStepPMF`, `mrkKernel`, `mrkPathLaw`.
  - Theorem 1 (`thm:cond_exp_conv`): `mrkSqError`.
  - Proof of Theorem 2 (`thm:almost_sure`): `mrkPermSqError`, `mrkMinStepNorm`,
    `mrkReachable`.
-/

@[expose] public section

namespace Papers.arxiv_2212_03962

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal InnerProductSpace

/-! ### 1. State Space, Class Membership, and Uniqueness up to Relabeling -/

/-- State space of `(n + 1)` regressor vectors in `ℝ^d` for Multi-Randomized Kaczmarz. -/
abbrev MRKState (n d : ℕ) : Type := Fin (n + 1) → EuclideanSpace ℝ (Fin d)

section ProblemPredicates

variable {n d m : ℕ}

/-- Class membership predicate: row `ℓ` of `(M, b)` belongs to class `i` with respect to
regressor family `x_star` if `M ℓ ⬝ᵥ (x_star i).ofLp = b ℓ`. -/
def IsInClass (M : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (x_star : MRKState n d) (ℓ : Fin m) (i : Fin (n + 1)) : Prop :=
  M ℓ ⬝ᵥ (x_star i).ofLp = b ℓ

@[simp, grind =]
theorem isInClass_iff (M : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (x_star : MRKState n d) (ℓ : Fin m) (i : Fin (n + 1)) :
    IsInClass M b x_star ℓ i ↔ M ℓ ⬝ᵥ (x_star i).ofLp = b ℓ :=
  Iff.rfl

/-- Multi-class system consistency: every row `ℓ` belongs to at least one class `i`. -/
def IsConsistentMultiSystem (M : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (x_star : MRKState n d) : Prop :=
  ∀ ℓ : Fin m, ∃ i : Fin (n + 1), IsInClass M b x_star ℓ i

@[simp, grind =]
theorem isConsistentMultiSystem_iff (M : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (x_star : MRKState n d) :
    IsConsistentMultiSystem M b x_star ↔
      ∀ ℓ : Fin m, ∃ i : Fin (n + 1), M ℓ ⬝ᵥ (x_star i).ofLp = b ℓ :=
  Iff.rfl

/-- Relabeling invariance of multi-system consistency under permutations of class indices. -/
theorem IsConsistentMultiSystem.comp_perm {M : Matrix (Fin m) (Fin d) ℝ} {b : Fin m → ℝ}
    {x_star : MRKState n d} (hcons : IsConsistentMultiSystem M b x_star)
    (σ : Equiv.Perm (Fin (n + 1))) :
    IsConsistentMultiSystem M b (x_star ∘ σ) := fun ℓ ↦ by
  obtain ⟨i, hi⟩ := hcons ℓ
  exact ⟨σ.symm i, by simpa [isInClass_iff] using hi⟩

/-- Relabeling uniqueness condition: the solution tuple `x_star` to the multi-class linear system
`(M, b)` is unique up to relabeling by a permutation `σ` of `Fin (n + 1)`. -/
def IsUniqueUpToRelabeling (M : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (x_star : MRKState n d) : Prop :=
  ∀ y : MRKState n d, IsConsistentMultiSystem M b y →
    ∃ σ : Equiv.Perm (Fin (n + 1)), ∀ i : Fin (n + 1), x_star i = y (σ i)

@[simp, grind =]
theorem isUniqueUpToRelabeling_iff (M : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (x_star : MRKState n d) :
    IsUniqueUpToRelabeling M b x_star ↔
      ∀ y : MRKState n d, IsConsistentMultiSystem M b y →
        ∃ σ : Equiv.Perm (Fin (n + 1)), ∀ i : Fin (n + 1), x_star i = y (σ i) :=
  Iff.rfl

/-- Equivalent `y = x_star ∘ σ` formulation of `IsUniqueUpToRelabeling`. -/
theorem IsUniqueUpToRelabeling.exists_eq_comp {M : Matrix (Fin m) (Fin d) ℝ} {b : Fin m → ℝ}
    {x_star : MRKState n d} (huniq : IsUniqueUpToRelabeling M b x_star)
    {y : MRKState n d} (hy : IsConsistentMultiSystem M b y) :
    ∃ σ : Equiv.Perm (Fin (n + 1)), y = x_star ∘ σ := by
  obtain ⟨σ, hσ⟩ := huniq y hy
  refine ⟨σ.symm, funext fun j ↦ ?_⟩
  simpa using (hσ (σ.symm j)).symm

/-- Relabeling invariance of `IsUniqueUpToRelabeling` under permutations of class indices. -/
theorem IsUniqueUpToRelabeling.comp_perm {M : Matrix (Fin m) (Fin d) ℝ} {b : Fin m → ℝ}
    {x_star : MRKState n d} (huniq : IsUniqueUpToRelabeling M b x_star)
    (τ : Equiv.Perm (Fin (n + 1))) :
    IsUniqueUpToRelabeling M b (x_star ∘ τ) := fun y hy ↦ by
  obtain ⟨σ, hσ⟩ := huniq y hy
  exact ⟨τ.trans σ, fun i ↦ hσ (τ i)⟩

end ProblemPredicates

/-! ### 2. Algorithm 1 Step Mechanics (`mrkCoeff`, `mrkSelectMin`, `mrkUpdate`) -/

section StepMechanics

variable {n d m : ℕ}

private lemma inner_toLp_left_mrk (a : Fin d → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    ⟪WithLp.toLp 2 a, v⟫_ℝ = a ⬝ᵥ v.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private lemma norm_toLp_sq_mrk (a : Fin d → ℝ) :
    ‖WithLp.toLp 2 a‖ ^ 2 = a ⬝ᵥ a := by
  rw [← real_inner_self_eq_norm_sq, inner_toLp_left_mrk]

/-- Signed MRK step coefficient `(M ℓ ⬝ᵥ (x i).ofLp - b ℓ) / (M ℓ ⬝ᵥ M ℓ)`. -/
noncomputable def mrkCoeff (M : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (x : MRKState n d) (ℓ : Fin m) (i : Fin (n + 1)) : ℝ :=
  (M ℓ ⬝ᵥ (x i).ofLp - b ℓ) / (M ℓ ⬝ᵥ M ℓ)

theorem mrkCoeff_def (M : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (x : MRKState n d) (ℓ : Fin m) (i : Fin (n + 1)) :
    mrkCoeff M b x ℓ i = (M ℓ ⬝ᵥ (x i).ofLp - b ℓ) / (M ℓ ⬝ᵥ M ℓ) := rfl

@[fun_prop]
theorem continuous_mrkCoeff (M : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (ℓ : Fin m) (i : Fin (n + 1)) :
    Continuous (fun x : MRKState n d ↦ mrkCoeff M b x ℓ i) := by
  unfold mrkCoeff
  have hdot : Continuous (fun x : MRKState n d ↦ M ℓ ⬝ᵥ (x i).ofLp) := by
    simp_rw [dotProduct]
    refine continuous_finsetSum Finset.univ fun j _ ↦ ?_
    refine continuous_const.mul ?_
    exact (continuous_apply j).comp
      ((PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)).comp (continuous_apply i))
  exact (hdot.sub continuous_const).div_const _

@[fun_prop]
theorem measurable_mrkCoeff (M : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (ℓ : Fin m) (i : Fin (n + 1)) :
    Measurable (fun x : MRKState n d ↦ mrkCoeff M b x ℓ i) :=
  (continuous_mrkCoeff M b ℓ i).measurable

/-- Normalized hyperplane distance `|M ℓ ⬝ᵥ (x i).ofLp - b ℓ| / ‖WithLp.toLp 2 (M ℓ)‖`. -/
noncomputable def mrkResidual (M : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (x : MRKState n d) (ℓ : Fin m) (i : Fin (n + 1)) : ℝ :=
  |M ℓ ⬝ᵥ (x i).ofLp - b ℓ| / ‖WithLp.toLp 2 (M ℓ)‖

theorem mrkResidual_def (M : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (x : MRKState n d) (ℓ : Fin m) (i : Fin (n + 1)) :
    mrkResidual M b x ℓ i = |M ℓ ⬝ᵥ (x i).ofLp - b ℓ| / ‖WithLp.toLp 2 (M ℓ)‖ := rfl

theorem mrkResidual_nonneg (M : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (x : MRKState n d) (ℓ : Fin m) (i : Fin (n + 1)) :
    0 ≤ mrkResidual M b x ℓ i :=
  div_nonneg (abs_nonneg _) (norm_nonneg _)

/-- Exact identity relating normalized hyperplane residual and step-coefficient magnitude:
`mrkResidual M b x ℓ i = |mrkCoeff M b x ℓ i| * ‖WithLp.toLp 2 (M ℓ)‖`. -/
theorem mrkResidual_eq_abs_mrkCoeff_mul (M : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (x : MRKState n d) (ℓ : Fin m) (i : Fin (n + 1)) :
    mrkResidual M b x ℓ i = |mrkCoeff M b x ℓ i| * ‖WithLp.toLp 2 (M ℓ)‖ := by
  by_cases hM : M ℓ = 0
  · simp [mrkResidual_def, mrkCoeff_def, hM]
  · have hnorm : ‖WithLp.toLp 2 (M ℓ)‖ ≠ 0 := by
      intro h0
      apply hM
      have h0' : WithLp.toLp 2 (M ℓ) = 0 := norm_eq_zero.mp h0
      exact funext fun j ↦ congr_fun (congr_arg WithLp.ofLp h0') j
    have hsq : M ℓ ⬝ᵥ M ℓ = ‖WithLp.toLp 2 (M ℓ)‖ ^ 2 := (norm_toLp_sq_mrk (M ℓ)).symm
    have hpos : 0 < M ℓ ⬝ᵥ M ℓ := by
      rw [hsq]
      exact pow_pos (lt_of_le_of_ne (norm_nonneg _) hnorm.symm) 2
    rw [mrkResidual_def, mrkCoeff_def, abs_div, abs_of_pos hpos, hsq, sq]
    field_simp [hnorm]

@[fun_prop]
theorem continuous_mrkResidual (M : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (ℓ : Fin m) (i : Fin (n + 1)) :
    Continuous (fun x : MRKState n d ↦ mrkResidual M b x ℓ i) := by
  simp_rw [mrkResidual_eq_abs_mrkCoeff_mul]
  exact ((continuous_mrkCoeff M b ℓ i).abs).mul continuous_const

@[fun_prop]
theorem measurable_mrkResidual (M : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (ℓ : Fin m) (i : Fin (n + 1)) :
    Measurable (fun x : MRKState n d ↦ mrkResidual M b x ℓ i) :=
  (continuous_mrkResidual M b ℓ i).measurable

/-- Cauchy–Schwarz bound: if `x_star` satisfies row `ℓ` at class `i`, then
`mrkResidual M b x ℓ i ≤ ‖x i - x_star i‖`. -/
theorem mrkResidual_le_norm_sub {M : Matrix (Fin m) (Fin d) ℝ} {b : Fin m → ℝ}
    {x x_star : MRKState n d} {ℓ : Fin m} {i : Fin (n + 1)} (hi : IsInClass M b x_star ℓ i) :
    mrkResidual M b x ℓ i ≤ ‖x i - x_star i‖ := by
  by_cases hM : M ℓ = 0
  · simp [mrkResidual_def, hM]
  · have hnorm_pos : 0 < ‖WithLp.toLp 2 (M ℓ)‖ := norm_pos_iff.mpr fun h0 ↦
      hM (funext fun j ↦ congr_fun (congr_arg WithLp.ofLp h0) j)
    have hdot : M ℓ ⬝ᵥ (x i).ofLp - b ℓ = ⟪WithLp.toLp 2 (M ℓ), x i - x_star i⟫_ℝ := by
      rw [inner_toLp_left_mrk, WithLp.ofLp_sub, dotProduct_sub,
        (isInClass_iff M b x_star ℓ i).mp hi]
    rw [mrkResidual_def, hdot, div_le_iff₀ hnorm_pos]
    exact (abs_real_inner_le_norm (WithLp.toLp 2 (M ℓ)) (x i - x_star i)).trans_eq (mul_comm _ _)

/-- Canonical measurable argmin selector `s = argmin_{i} |mrkCoeff M b x ℓ i|`, breaking ties by
choosing the smallest index in `Fin (n + 1)`. -/
noncomputable def mrkSelectMin (M : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (x : MRKState n d) (ℓ : Fin m) : Fin (n + 1) :=
  @Finset.min' (Fin (n + 1)) _
    (@Finset.filter (Fin (n + 1)) (fun i ↦ ∀ j, |mrkCoeff M b x ℓ i| ≤ |mrkCoeff M b x ℓ j|)
      (Classical.decPred _) Finset.univ)
    (by
      obtain ⟨i, _, himin⟩ :=
        Finset.exists_min_image Finset.univ (fun i : Fin (n + 1) ↦ |mrkCoeff M b x ℓ i|)
          Finset.univ_nonempty
      refine ⟨i, (@Finset.mem_filter (Fin (n + 1)) _ (Classical.decPred _) Finset.univ i).mpr
        ⟨Finset.mem_univ i, fun j ↦ himin j (Finset.mem_univ j)⟩⟩)

theorem mrkSelectMin_spec (M : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (x : MRKState n d) (ℓ : Fin m) (j : Fin (n + 1)) :
    |mrkCoeff M b x ℓ (mrkSelectMin M b x ℓ)| ≤ |mrkCoeff M b x ℓ j| := by
  let p : Fin (n + 1) → Prop := fun a ↦ ∀ j', |mrkCoeff M b x ℓ a| ≤ |mrkCoeff M b x ℓ j'|
  let S : Finset (Fin (n + 1)) := @Finset.filter (Fin (n + 1)) p (Classical.decPred p) Finset.univ
  have hS : S.Nonempty := by
    obtain ⟨a, _, ha⟩ := Finset.exists_min_image Finset.univ
      (fun a : Fin (n + 1) ↦ |mrkCoeff M b x ℓ a|) Finset.univ_nonempty
    exact ⟨a, (@Finset.mem_filter (Fin (n + 1)) p (Classical.decPred p) Finset.univ a).mpr
      ⟨Finset.mem_univ a, fun j' ↦ ha j' (Finset.mem_univ j')⟩⟩
  have hmem := (@Finset.mem_filter (Fin (n + 1)) p (Classical.decPred p) Finset.univ
    (S.min' hS)).mp (S.min'_mem hS)
  exact hmem.2 j

theorem mrkResidual_mrkSelectMin_le (M : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (x : MRKState n d) (ℓ : Fin m) (j : Fin (n + 1)) :
    mrkResidual M b x ℓ (mrkSelectMin M b x ℓ) ≤ mrkResidual M b x ℓ j := by
  simp only [mrkResidual_eq_abs_mrkCoeff_mul]
  exact mul_le_mul_of_nonneg_right (mrkSelectMin_spec M b x ℓ j) (norm_nonneg _)

/-- Strict residual separation forces `mrkSelectMin` away from any index `j` whose residual
strictly exceeds the minimal residual. -/
theorem mrkSelectMin_ne_of_lt {M : Matrix (Fin m) (Fin d) ℝ} {b : Fin m → ℝ}
    {x : MRKState n d} {ℓ : Fin m} {i j : Fin (n + 1)}
    (hlt : |mrkCoeff M b x ℓ i| < |mrkCoeff M b x ℓ j|) :
    mrkSelectMin M b x ℓ ≠ j := fun h ↦
  not_lt_of_ge (mrkSelectMin_spec M b x ℓ i) (h ▸ hlt)

theorem mrkSelectMin_eq_iff (M : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (x : MRKState n d) (ℓ : Fin m) (i : Fin (n + 1)) :
    mrkSelectMin M b x ℓ = i ↔
      (∀ j : Fin (n + 1), |mrkCoeff M b x ℓ i| ≤ |mrkCoeff M b x ℓ j|) ∧
      (∀ k : Fin (n + 1), k < i →
        ∃ j : Fin (n + 1), |mrkCoeff M b x ℓ j| < |mrkCoeff M b x ℓ k|) := by
  let p : Fin (n + 1) → Prop := fun a ↦ ∀ j, |mrkCoeff M b x ℓ a| ≤ |mrkCoeff M b x ℓ j|
  let S : Finset (Fin (n + 1)) := @Finset.filter (Fin (n + 1)) p (Classical.decPred p) Finset.univ
  have hS : S.Nonempty := by
    obtain ⟨a, _, ha⟩ := Finset.exists_min_image Finset.univ
      (fun a : Fin (n + 1) ↦ |mrkCoeff M b x ℓ a|) Finset.univ_nonempty
    exact ⟨a, (@Finset.mem_filter (Fin (n + 1)) p (Classical.decPred p) Finset.univ a).mpr
      ⟨Finset.mem_univ a, fun j ↦ ha j (Finset.mem_univ j)⟩⟩
  change S.min' hS = i ↔ _
  constructor
  · rintro rfl
    have hmem := ((@Finset.mem_filter (Fin (n + 1)) p (Classical.decPred p) Finset.univ
      (S.min' hS)).mp (S.min'_mem hS)).2
    refine ⟨hmem, fun k hk ↦ ?_⟩
    by_contra hnot
    push Not at hnot
    have hk_mem : k ∈ S :=
      (@Finset.mem_filter (Fin (n + 1)) p (Classical.decPred p) Finset.univ k).mpr
        ⟨Finset.mem_univ k, hnot⟩
    exact not_le_of_gt hk (S.min'_le k hk_mem)
  · rintro ⟨hmin, hleast⟩
    have hi_mem : i ∈ S :=
      (@Finset.mem_filter (Fin (n + 1)) p (Classical.decPred p) Finset.univ i).mpr
        ⟨Finset.mem_univ i, hmin⟩
    refine le_antisymm (S.min'_le i hi_mem) ?_
    by_contra hlt
    push Not at hlt
    obtain ⟨j, hj⟩ := hleast (S.min' hS) hlt
    have hmem := ((@Finset.mem_filter (Fin (n + 1)) p (Classical.decPred p) Finset.univ
      (S.min' hS)).mp (S.min'_mem hS)).2 j
    exact absurd hmem (not_le_of_gt hj)

@[fun_prop]
theorem measurable_mrkSelectMin (M : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ) (ℓ : Fin m) :
    Measurable (fun x : MRKState n d ↦ mrkSelectMin M b x ℓ) := by
  intro s _
  have hpre : (fun x : MRKState n d ↦ mrkSelectMin M b x ℓ) ⁻¹' s =
      ⋃ i ∈ s, {x : MRKState n d | mrkSelectMin M b x ℓ = i} := by
    ext x; simp
  rw [hpre]
  refine MeasurableSet.biUnion s.to_countable fun i _ ↦ ?_
  have heq : {x : MRKState n d | mrkSelectMin M b x ℓ = i} =
      (⋂ j : Fin (n + 1), {x : MRKState n d | |mrkCoeff M b x ℓ i| ≤ |mrkCoeff M b x ℓ j|}) ∩
      (⋂ (k : Fin (n + 1)) (_ : k < i),
        ⋃ j : Fin (n + 1), {x : MRKState n d | |mrkCoeff M b x ℓ j| < |mrkCoeff M b x ℓ k|}) := by
    ext x
    simp [mrkSelectMin_eq_iff]
  rw [heq]
  have habs (a : Fin (n + 1)) : Measurable (fun x : MRKState n d ↦ |mrkCoeff M b x ℓ a|) :=
    continuous_abs.measurable.comp (measurable_mrkCoeff M b ℓ a)
  refine (MeasurableSet.iInter fun j ↦ ?_).inter (MeasurableSet.iInter fun k ↦
    MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun j ↦ ?_)
  · exact measurableSet_le (habs i) (habs j)
  · exact measurableSet_lt (habs j) (habs k)

/-- Single-step MRK update: replaces coordinate `t` by
`x t - (|mrkCoeff M b x ℓ s| * Real.sign (mrkCoeff M b x ℓ t)) • WithLp.toLp 2 (M ℓ)`,
leaving all coordinates `j ≠ t` unchanged. -/
noncomputable def mrkUpdate (M : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (x : MRKState n d) (ℓ : Fin m) (s t : Fin (n + 1)) : MRKState n d :=
  Function.update x t
    (x t - (|mrkCoeff M b x ℓ s| * Real.sign (mrkCoeff M b x ℓ t)) • WithLp.toLp 2 (M ℓ))

theorem mrkUpdate_def (M : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (x : MRKState n d) (ℓ : Fin m) (s t : Fin (n + 1)) :
    mrkUpdate M b x ℓ s t = Function.update x t
      (x t - (|mrkCoeff M b x ℓ s| * Real.sign (mrkCoeff M b x ℓ t)) • WithLp.toLp 2 (M ℓ)) := rfl

@[simp, grind =]
theorem mrkUpdate_apply_self (M : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (x : MRKState n d) (ℓ : Fin m) (s t : Fin (n + 1)) :
    mrkUpdate M b x ℓ s t t =
      x t - (|mrkCoeff M b x ℓ s| * Real.sign (mrkCoeff M b x ℓ t)) • WithLp.toLp 2 (M ℓ) :=
  Function.update_self t _ x

@[simp, grind =]
theorem mrkUpdate_apply_ne (M : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (x : MRKState n d) (ℓ : Fin m) (s t j : Fin (n + 1)) (hj : j ≠ t) :
    mrkUpdate M b x ℓ s t j = x j :=
  Function.update_of_ne hj _ x

private theorem measurable_real_sign : Measurable Real.sign :=
  Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_const measurable_id)
      measurable_const measurable_const)

@[fun_prop]
theorem measurable_mrkUpdate (M : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (ℓ : Fin m) (s t : Fin (n + 1)) :
    Measurable (fun x : MRKState n d ↦ mrkUpdate M b x ℓ s t) := by
  refine measurable_pi_iff.2 fun j ↦ ?_
  by_cases hj : j = t
  · rw [hj]
    simp only [mrkUpdate_apply_self]
    refine (measurable_pi_apply t).sub ?_
    exact ((continuous_abs.measurable.comp (measurable_mrkCoeff M b ℓ s)).mul
      (measurable_real_sign.comp (measurable_mrkCoeff M b ℓ t))).smul measurable_const
  · simp only [mrkUpdate_apply_ne M b _ ℓ s t j hj]
    exact measurable_pi_apply j

@[fun_prop]
theorem measurable_mrkUpdate_selectMin (M : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (ℓ : Fin m) (t : Fin (n + 1)) :
    Measurable (fun x : MRKState n d ↦ mrkUpdate M b x ℓ (mrkSelectMin M b x ℓ) t) := by
  refine measurable_pi_iff.2 fun j ↦ ?_
  have hpi : (fun x : MRKState n d ↦ mrkUpdate M b x ℓ (mrkSelectMin M b x ℓ) t j) =
      fun x ↦ ∑ s : Fin (n + 1), if mrkSelectMin M b x ℓ = s
        then mrkUpdate M b x ℓ s t j else 0 := by
    ext x
    simp
  rw [hpi]
  refine Finset.measurable_sum Finset.univ fun s _ ↦ ?_
  exact Measurable.ite
    ((measurable_mrkSelectMin M b ℓ) (measurableSet_singleton s))
    ((measurable_pi_apply j).comp (measurable_mrkUpdate M b ℓ s t))
    measurable_const

private lemma abs_mul_sign_eq_div_mul {a c : ℝ} (hac : |a| ≤ |c|) :
    |a| * Real.sign c = (|a| / |c|) * c := by
  obtain hc | rfl | hc := lt_trichotomy c 0
  · rw [Real.sign_of_neg hc, abs_of_neg hc]
    have hne : c ≠ 0 := hc.ne
    field_simp [hne]
  · simp only [abs_zero] at hac
    have ha0 : a = 0 := abs_eq_zero.mp (le_antisymm hac (abs_nonneg _))
    simp [ha0]
  · rw [Real.sign_of_pos hc, abs_of_pos hc]
    have hne : c ≠ 0 := hc.ne'
    field_simp [hne]

/-- Whenever `|mrkCoeff M b x ℓ s| ≤ |mrkCoeff M b x ℓ t|`, updating coordinate `t` with
magnitude `|c_s|` and sign `c_t` is a relaxed Kaczmarz step with relaxation parameter
`α = |c_s| / |c_t| ∈ [0, 1]`. -/
theorem mrkUpdate_apply_self_eq_relaxedKaczmarzStep {M : Matrix (Fin m) (Fin d) ℝ}
    {b : Fin m → ℝ} {x : MRKState n d} {ℓ : Fin m} {s t : Fin (n + 1)}
    (hle : |mrkCoeff M b x ℓ s| ≤ |mrkCoeff M b x ℓ t|) :
    let α : ℝ := |mrkCoeff M b x ℓ s| / |mrkCoeff M b x ℓ t|
    α ∈ Set.Icc 0 1 ∧
      mrkUpdate M b x ℓ s t t = Matrix.relaxedKaczmarzStep α (M ℓ) (b ℓ) (x t) := by
  dsimp only
  have hα0 : 0 ≤ |mrkCoeff M b x ℓ s| / |mrkCoeff M b x ℓ t| :=
    div_nonneg (abs_nonneg _) (abs_nonneg _)
  have hα1 : |mrkCoeff M b x ℓ s| / |mrkCoeff M b x ℓ t| ≤ 1 := by
    by_cases ht : |mrkCoeff M b x ℓ t| = 0
    · simp [ht]
    · exact (div_le_one (lt_of_le_of_ne (abs_nonneg _) (Ne.symm ht))).mpr hle
  refine ⟨⟨hα0, hα1⟩, ?_⟩
  rw [mrkUpdate_apply_self, Matrix.relaxedKaczmarzStep_eq_sub_smul, abs_mul_sign_eq_div_mul hle]
  simp only [mrkCoeff_def]

/-- When `t = s`, `mrkUpdate M b x ℓ s s s` is the exact full single-row Kaczmarz projection
`WithLp.toLp 2 (Matrix.kaczmarzStep (M ℓ) (b ℓ) (x s).ofLp)`. -/
theorem mrkUpdate_apply_self_eq_kaczmarzStep (M : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (x : MRKState n d) (ℓ : Fin m) (s : Fin (n + 1)) :
    mrkUpdate M b x ℓ s s s =
      WithLp.toLp 2 (Matrix.kaczmarzStep (M ℓ) (b ℓ) (x s).ofLp) := by
  rw [mrkUpdate_apply_self, Matrix.kaczmarzStep_toLp, Matrix.kaczmarzAffineOffset_def,
    Matrix.kaczmarzProjLin_def]
  have hsign : |mrkCoeff M b x ℓ s| * Real.sign (mrkCoeff M b x ℓ s) = mrkCoeff M b x ℓ s := by
    rw [abs_mul_sign_eq_div_mul le_rfl]
    by_cases hs : mrkCoeff M b x ℓ s = 0
    · simp [hs]
    · simp [abs_ne_zero.mpr hs]
  rw [hsign, mrkCoeff_def]
  apply WithLp.ofLp_injective 2
  ext j
  simp [sub_div]
  ring

/-- Case (a) Pythagorean identity: when `t = s` and `x_star s` solves row `ℓ` (`M ℓ ≠ 0`),
`‖mrkUpdate M b x ℓ s s s - x_star s‖ ^ 2 = ‖x s - x_star s‖ ^ 2 - mrkResidual M b x ℓ s ^ 2`. -/
theorem norm_sq_mrkUpdate_self_of_isInClass {M : Matrix (Fin m) (Fin d) ℝ} {ℓ : Fin m}
    (hM : M ℓ ≠ 0) {b : Fin m → ℝ} {x x_star : MRKState n d} {s : Fin (n + 1)}
    (hs : IsInClass M b x_star ℓ s) :
    ‖mrkUpdate M b x ℓ s s s - x_star s‖ ^ 2 =
      ‖x s - x_star s‖ ^ 2 - mrkResidual M b x ℓ s ^ 2 := by
  rw [mrkUpdate_apply_self_eq_kaczmarzStep]
  have hpyth := Matrix.dotProduct_sub_self_eq_kaczmarzStep_add hM
    ((isInClass_iff M b x_star ℓ s).mp hs) (x := (x s).ofLp)
  dsimp only at hpyth
  have h1 : ‖WithLp.toLp 2 (Matrix.kaczmarzStep (M ℓ) (b ℓ) (x s).ofLp) - x_star s‖ ^ 2 =
      (Matrix.kaczmarzStep (M ℓ) (b ℓ) (x s).ofLp - (x_star s).ofLp) ⬝ᵥ
        (Matrix.kaczmarzStep (M ℓ) (b ℓ) (x s).ofLp - (x_star s).ofLp) := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rfl
  have h2 : ‖x s - x_star s‖ ^ 2 = ((x s).ofLp - (x_star s).ofLp) ⬝ᵥ
      ((x s).ofLp - (x_star s).ofLp) := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rfl
  have h3 : mrkResidual M b x ℓ s ^ 2 =
      (M ℓ ⬝ᵥ (x s).ofLp - b ℓ) ^ 2 / (M ℓ ⬝ᵥ M ℓ) := by
    rw [mrkResidual_def, div_pow, sq_abs, norm_toLp_sq_mrk]
  rw [h1, h2, h3]
  linarith

/-- Obtuse-triangle squared-error reduction for a relaxed step: whenever `M ℓ ≠ 0`,
`|mrkCoeff M b x ℓ s| ≤ |mrkCoeff M b x ℓ t|`, and `x_star t` solves row `ℓ`,
`‖mrkUpdate M b x ℓ s t t - x_star t‖ ^ 2 + mrkResidual M b x ℓ s ^ 2 ≤ ‖x t - x_star t‖ ^ 2`. -/
theorem norm_sq_mrkUpdate_add_residual_sq_le {M : Matrix (Fin m) (Fin d) ℝ} {ℓ : Fin m}
    (hM : M ℓ ≠ 0) {b : Fin m → ℝ} {x x_star : MRKState n d} {s t : Fin (n + 1)}
    (hle : |mrkCoeff M b x ℓ s| ≤ |mrkCoeff M b x ℓ t|) (ht : IsInClass M b x_star ℓ t) :
    ‖mrkUpdate M b x ℓ s t t - x_star t‖ ^ 2 + mrkResidual M b x ℓ s ^ 2 ≤
      ‖x t - x_star t‖ ^ 2 := by
  obtain ⟨hα, hstep⟩ := mrkUpdate_apply_self_eq_relaxedKaczmarzStep hle
  have hobtuse := Matrix.norm_sq_relaxedKaczmarzStep_sub_add_le hα hM (v := x t)
    ((isInClass_iff M b x_star ℓ t).mp ht)
  have hstep_norm :
      ‖mrkUpdate M b x ℓ s t t - x t‖ = mrkResidual M b x ℓ s := by
    rw [mrkUpdate_apply_self, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_mul, abs_abs]
    have hsign_abs : |Real.sign (mrkCoeff M b x ℓ t)| = 1 ∨ mrkCoeff M b x ℓ t = 0 := by
      rcases lt_trichotomy (mrkCoeff M b x ℓ t) 0 with hc | h0 | hc
      · exact Or.inl (by rw [Real.sign_of_neg hc, abs_neg, abs_one])
      · exact Or.inr h0
      · exact Or.inl (by rw [Real.sign_of_pos hc, abs_one])
    rcases hsign_abs with hs1 | h0
    · rw [hs1, mul_one, mrkResidual_eq_abs_mrkCoeff_mul]
    · simp only [h0, abs_zero] at hle
      have hs0 : mrkCoeff M b x ℓ s = 0 := abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
      simp [hs0, mrkResidual_eq_abs_mrkCoeff_mul]
  rw [← hstep, hstep_norm] at hobtuse
  exact hobtuse

/-- Case (c) triangle/Young bound: for any update index `j`,
`‖mrkUpdate M b x ℓ s j j - x_star j‖ ^ 2 ≤ 2 * ‖x j - x_star j‖ ^ 2 + 2 * ‖x s - x_star s‖ ^ 2`
provided `x_star s` solves row `ℓ`. -/
theorem norm_sq_mrkUpdate_swap_le {M : Matrix (Fin m) (Fin d) ℝ} {b : Fin m → ℝ}
    {x x_star : MRKState n d} {ℓ : Fin m} {s j : Fin (n + 1)}
    (hs : IsInClass M b x_star ℓ s) :
    ‖mrkUpdate M b x ℓ s j j - x_star j‖ ^ 2 ≤
      2 * ‖x j - x_star j‖ ^ 2 + 2 * ‖x s - x_star s‖ ^ 2 := by
  have hstep : ‖mrkUpdate M b x ℓ s j j - x j‖ ≤ ‖x s - x_star s‖ := by
    rw [mrkUpdate_apply_self, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, abs_mul,
      abs_abs]
    have hsign_le : |Real.sign (mrkCoeff M b x ℓ j)| ≤ 1 := by
      rcases Real.sign_apply_eq (mrkCoeff M b x ℓ j) with h | h | h <;> simp [h]
    have h1 : |mrkCoeff M b x ℓ s| * |Real.sign (mrkCoeff M b x ℓ j)| * ‖WithLp.toLp 2 (M ℓ)‖ ≤
        |mrkCoeff M b x ℓ s| * ‖WithLp.toLp 2 (M ℓ)‖ := by
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact mul_le_of_le_one_right (abs_nonneg _) hsign_le
    rw [← mrkResidual_eq_abs_mrkCoeff_mul] at h1
    exact h1.trans (mrkResidual_le_norm_sub hs)
  have htri : ‖mrkUpdate M b x ℓ s j j - x_star j‖ ≤
      ‖x j - x_star j‖ + ‖x s - x_star s‖ := by
    calc ‖mrkUpdate M b x ℓ s j j - x_star j‖
        = ‖(mrkUpdate M b x ℓ s j j - x j) + (x j - x_star j)‖ := by abel_nf
      _ ≤ ‖mrkUpdate M b x ℓ s j j - x j‖ + ‖x j - x_star j‖ := norm_add_le _ _
      _ ≤ ‖x j - x_star j‖ + ‖x s - x_star s‖ := by linarith
  have hsq : ‖mrkUpdate M b x ℓ s j j - x_star j‖ ^ 2 ≤
      (‖x j - x_star j‖ + ‖x s - x_star s‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖x j - x_star j‖ - ‖x s - x_star s‖)]

end StepMechanics

/-! ### 3. Swap Sampling PMF, Markov Transition Kernel, and Path Law -/

section MarkovKernel

variable {n d m : ℕ}

private lemma swapWeight_nonneg (n : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (s t : Fin (n + 1)) :
    0 ≤ (if t = s then 1 - r else 0) + r / (n + 1 : ℝ) := by
  have h1 : 0 ≤ if t = s then 1 - r else 0 := by split_ifs <;> linarith
  have h2 : 0 ≤ r / (n + 1 : ℝ) := div_nonneg hr0 (by positivity)
  linarith

/-- Swap sampling distribution over `Fin (n + 1)`: selects `s` with extra probability `1 - r`,
plus uniform probability `r / (n + 1)` on every index `t : Fin (n + 1)`. -/
noncomputable def swapChoicePMF (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (s : Fin (n + 1)) : PMF (Fin (n + 1)) :=
  PMF.ofFintype (fun t ↦ ENNReal.ofReal ((if t = s then 1 - r else 0) + r / (n + 1 : ℝ))) (by
    have hnonneg : ∀ t ∈ (Finset.univ : Finset (Fin (n + 1))),
        0 ≤ (if t = s then 1 - r else 0) + r / (n + 1 : ℝ) := fun t _ ↦ by
      have h1 : 0 ≤ if t = s then 1 - r else 0 := by split_ifs <;> linarith
      have h2 : 0 ≤ r / (n + 1 : ℝ) := div_nonneg hr0 (by positivity)
      linarith
    rw [← ENNReal.ofReal_sum_of_nonneg hnonneg]
    have hsum : (∑ t : Fin (n + 1), ((if t = s then 1 - r else 0) + r / (n + 1 : ℝ))) = 1 := by
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
        Nat.cast_one]
      have hne : (n : ℝ) + 1 ≠ 0 := by positivity
      rw [mul_div_cancel₀ _ hne]
      ring
    rw [hsum, ENNReal.ofReal_one])

theorem swapChoicePMF_apply (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (s t : Fin (n + 1)) :
    swapChoicePMF r hr0 hr1 s t =
      ENNReal.ofReal ((if t = s then 1 - r else 0) + r / (n + 1 : ℝ)) :=
  rfl

@[simp, grind =]
theorem swapChoicePMF_toReal (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (s t : Fin (n + 1)) :
    (swapChoicePMF r hr0 hr1 s t).toReal = (if t = s then 1 - r else 0) + r / (n + 1 : ℝ) := by
  rw [swapChoicePMF_apply]
  exact ENNReal.toReal_ofReal (swapWeight_nonneg n hr0 hr1 s t)

theorem swapChoicePMF_toReal_self (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (s : Fin (n + 1)) :
    (swapChoicePMF r hr0 hr1 s s).toReal = 1 - r + r / (n + 1 : ℝ) := by
  simp

theorem swapChoicePMF_toReal_ne (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {s t : Fin (n + 1)}
    (ht : t ≠ s) :
    (swapChoicePMF r hr0 hr1 s t).toReal = r / (n + 1 : ℝ) := by
  simp [ht]

theorem swapChoicePMF_toReal_ge (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (s t : Fin (n + 1)) :
    r / (n + 1 : ℝ) ≤ (swapChoicePMF r hr0 hr1 s t).toReal := by
  rw [swapChoicePMF_toReal]
  split_ifs <;> linarith

/-- One-step MRK transition PMF on `MRKState n d` from state `x` with row sampling
distribution `D : PMF (Fin m)` and swap probability `r ∈ [0, 1]`. -/
noncomputable def mrkStepPMF (M : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (D : PMF (Fin m)) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (x : MRKState n d) : PMF (MRKState n d) :=
  D.bind fun ℓ ↦
    (swapChoicePMF r hr0 hr1 (mrkSelectMin M b x ℓ)).map
      fun t ↦ mrkUpdate M b x ℓ (mrkSelectMin M b x ℓ) t

theorem mrkStepPMF_def (M : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (D : PMF (Fin m)) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (x : MRKState n d) :
    mrkStepPMF M b D r hr0 hr1 x = D.bind fun ℓ ↦
      (swapChoicePMF r hr0 hr1 (mrkSelectMin M b x ℓ)).map
        fun t ↦ mrkUpdate M b x ℓ (mrkSelectMin M b x ℓ) t := rfl

private lemma mrkStepPMF_toMeasure_apply (M : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (D : PMF (Fin m)) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (x : MRKState n d)
    {s : Set (MRKState n d)} (hs : MeasurableSet s) :
    (mrkStepPMF M b D r hr0 hr1 x).toMeasure s =
      ∑ ℓ : Fin m, ∑ t : Fin (n + 1),
        (D ℓ * swapChoicePMF r hr0 hr1 (mrkSelectMin M b x ℓ) t) *
          s.indicator (fun _ ↦ (1 : ℝ≥0∞))
            (mrkUpdate M b x ℓ (mrkSelectMin M b x ℓ) t) := by
  rw [mrkStepPMF_def, PMF.toMeasure_bind_apply _ _ _ hs, tsum_fintype]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hg : Measurable (fun t : Fin (n + 1) ↦
      mrkUpdate M b x ℓ (mrkSelectMin M b x ℓ) t) := measurable_of_countable _
  rw [PMF.toMeasure_map_apply _ _ _ hg hs, PMF.toMeasure_apply_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases hmem : mrkUpdate M b x ℓ (mrkSelectMin M b x ℓ) t ∈ s <;>
    simp [hmem]

/-- Exact finite-sum-of-Diracs decomposition of `(mrkStepPMF M b D r hr0 hr1 x).toMeasure`. -/
theorem mrkStepPMF_toMeasure_eq_sum (M : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (D : PMF (Fin m)) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (x : MRKState n d) :
    (mrkStepPMF M b D r hr0 hr1 x).toMeasure =
      Measure.sum fun p : Fin m × Fin (n + 1) ↦
        (D p.1 * swapChoicePMF r hr0 hr1 (mrkSelectMin M b x p.1) p.2) •
          Measure.dirac (mrkUpdate M b x p.1 (mrkSelectMin M b x p.1) p.2) := by
  ext s hs
  rw [mrkStepPMF_toMeasure_apply M b D r hr0 hr1 x hs, Measure.sum_apply _ hs, tsum_fintype,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
  rfl

/-- Canonical Markov transition kernel `mrkKernel` for the MRK algorithm on `MRKState n d`. -/
noncomputable def mrkKernel (M : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (D : PMF (Fin m)) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    Kernel (MRKState n d) (MRKState n d) where
  toFun x := (mrkStepPMF M b D r hr0 hr1 x).toMeasure
  measurable' := by
    refine Measure.measurable_measure.2 fun s hs ↦ ?_
    have hfun : (fun x : MRKState n d ↦ (mrkStepPMF M b D r hr0 hr1 x).toMeasure s) =
        fun x ↦ ∑ ℓ : Fin m, ∑ t : Fin (n + 1),
          (D ℓ * swapChoicePMF r hr0 hr1 (mrkSelectMin M b x ℓ) t) *
            s.indicator (fun _ ↦ (1 : ℝ≥0∞))
              (mrkUpdate M b x ℓ (mrkSelectMin M b x ℓ) t) :=
      funext fun x ↦ mrkStepPMF_toMeasure_apply M b D r hr0 hr1 x hs
    rw [hfun]
    refine Finset.measurable_sum Finset.univ fun ℓ _ ↦
      Finset.measurable_sum Finset.univ fun t _ ↦ ?_
    have hf : Measurable (fun a : Fin (n + 1) ↦ swapChoicePMF r hr0 hr1 a t) :=
      measurable_of_countable _
    have hw : Measurable (fun x : MRKState n d ↦
        D ℓ * swapChoicePMF r hr0 hr1 (mrkSelectMin M b x ℓ) t) :=
      measurable_const.mul (hf.comp (measurable_mrkSelectMin M b ℓ))
    have hind : Measurable (fun x : MRKState n d ↦
        s.indicator (fun _ ↦ (1 : ℝ≥0∞))
          (mrkUpdate M b x ℓ (mrkSelectMin M b x ℓ) t)) :=
      (measurable_const.indicator hs).comp (measurable_mrkUpdate_selectMin M b ℓ t)
    exact hw.mul hind

@[simp, grind =]
theorem mrkKernel_apply (M : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (D : PMF (Fin m)) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (x : MRKState n d) :
    mrkKernel M b D r hr0 hr1 x = (mrkStepPMF M b D r hr0 hr1 x).toMeasure := rfl

instance instIsMarkovKernelMrkKernel (M : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (D : PMF (Fin m)) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    IsMarkovKernel (mrkKernel (n := n) M b D r hr0 hr1) :=
  ⟨fun x ↦ PMF.toMeasure.isProbabilityMeasure (mrkStepPMF M b D r hr0 hr1 x)⟩

theorem mrkKernel_eq_sum (M : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (D : PMF (Fin m)) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (x : MRKState n d) :
    mrkKernel M b D r hr0 hr1 x =
      Measure.sum fun p : Fin m × Fin (n + 1) ↦
        (D p.1 * swapChoicePMF r hr0 hr1 (mrkSelectMin M b x p.1) p.2) •
          Measure.dirac (mrkUpdate M b x p.1 (mrkSelectMin M b x p.1) p.2) :=
  mrkStepPMF_toMeasure_eq_sum M b D r hr0 hr1 x

/-- Every function on `MRKState n d` is integrable with respect to the finitely supported
one-step transition measure `mrkKernel M b D r hr0 hr1 x`. -/
theorem integrable_mrkKernel {E : Type*} [NormedAddCommGroup E] (M : Matrix (Fin m) (Fin d) ℝ)
    (b : Fin m → ℝ) (D : PMF (Fin m)) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (x : MRKState n d) (f : MRKState n d → E) :
    Integrable f (mrkKernel M b D r hr0 hr1 x) := by
  rw [mrkKernel_eq_sum]
  refine integrable_sum_dirac (fun p ↦ ENNReal.mul_ne_top (D.apply_ne_top p.1)
    ((swapChoicePMF r hr0 hr1 _).apply_ne_top p.2)) (Summable.of_finite)

/-- Exact finite-sum formula for one-step expectations against `mrkKernel`. -/
theorem integral_mrkKernel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (M : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ) (D : PMF (Fin m)) (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (x : MRKState n d) (f : MRKState n d → E) :
    ∫ y, f y ∂mrkKernel M b D r hr0 hr1 x =
      ∑ ℓ : Fin m, ∑ t : Fin (n + 1),
        ((D ℓ).toReal * (swapChoicePMF r hr0 hr1 (mrkSelectMin M b x ℓ) t).toReal) •
          f (mrkUpdate M b x ℓ (mrkSelectMin M b x ℓ) t) := by
  have hint := integrable_mrkKernel M b D r hr0 hr1 x f
  rw [mrkKernel_eq_sum] at hint ⊢
  rw [integral_sum_measure hint, tsum_fintype, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_mul]

/-- Canonical path law on `ℕ → MRKState n d` of the MRK Markov chain initialized at `x₀`. -/
noncomputable def mrkPathLaw (M : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (D : PMF (Fin m)) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (x₀ : MRKState n d) :
    Measure (ℕ → MRKState n d) :=
  markovChainLaw (Measure.dirac x₀) (mrkKernel M b D r hr0 hr1)

theorem mrkPathLaw_def (M : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (D : PMF (Fin m)) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (x₀ : MRKState n d) :
    mrkPathLaw M b D r hr0 hr1 x₀ =
      markovChainLaw (Measure.dirac x₀) (mrkKernel M b D r hr0 hr1) := rfl

instance instIsProbabilityMeasureMrkPathLaw (M : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (D : PMF (Fin m)) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (x₀ : MRKState n d) :
    IsProbabilityMeasure (mrkPathLaw M b D r hr0 hr1 x₀) := by
  rw [mrkPathLaw_def]
  infer_instance

end MarkovKernel

/-! ### 4. Error Functionals, Maximal Minimal Residual, and Reachability Invariant -/

section ErrorAndReachability

variable {n d m : ℕ}

/-- Squared error functional `e(x) = ∑ i : Fin (n + 1), ‖x i - x_star i‖ ^ 2`. -/
noncomputable def mrkSqError (x_star x : MRKState n d) : ℝ :=
  ∑ i : Fin (n + 1), ‖x i - x_star i‖ ^ 2

theorem mrkSqError_def (x_star x : MRKState n d) :
    mrkSqError x_star x = ∑ i : Fin (n + 1), ‖x i - x_star i‖ ^ 2 := rfl

theorem mrkSqError_nonneg (x_star x : MRKState n d) : 0 ≤ mrkSqError x_star x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp]
theorem mrkSqError_self (x_star : MRKState n d) : mrkSqError x_star x_star = 0 := by
  simp [mrkSqError_def]

theorem mrkSqError_eq_zero_iff (x_star x : MRKState n d) :
    mrkSqError x_star x = 0 ↔ x = x_star := by
  rw [mrkSqError_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp [funext_iff, sub_eq_zero]

@[fun_prop]
theorem continuous_mrkSqError (x_star : MRKState n d) :
    Continuous (mrkSqError x_star) := by
  unfold mrkSqError
  refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
  exact (((continuous_apply i).sub continuous_const).norm).pow 2

@[fun_prop]
theorem measurable_mrkSqError (x_star : MRKState n d) :
    Measurable (mrkSqError x_star) :=
  (continuous_mrkSqError x_star).measurable

/-- Permutation-invariant squared error `min_{σ} mrkSqError (x_star ∘ σ) x`. -/
noncomputable def mrkPermSqError (x_star x : MRKState n d) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    fun σ : Equiv.Perm (Fin (n + 1)) ↦ mrkSqError (x_star ∘ σ) x

theorem mrkPermSqError_def (x_star x : MRKState n d) :
    mrkPermSqError x_star x = Finset.univ.inf' Finset.univ_nonempty
      fun σ : Equiv.Perm (Fin (n + 1)) ↦ mrkSqError (x_star ∘ σ) x := rfl

theorem mrkPermSqError_nonneg (x_star x : MRKState n d) : 0 ≤ mrkPermSqError x_star x :=
  (Finset.le_inf'_iff _ _).mpr fun σ _ ↦ mrkSqError_nonneg (x_star ∘ σ) x

theorem mrkPermSqError_le (x_star x : MRKState n d) (σ : Equiv.Perm (Fin (n + 1))) :
    mrkPermSqError x_star x ≤ mrkSqError (x_star ∘ σ) x :=
  Finset.inf'_le _ (Finset.mem_univ σ)

private lemma continuous_finset_inf' {ι X : Type*} [TopologicalSpace X] {s : Finset ι}
    (hs : s.Nonempty) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.inf' hs (f · x)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a t ha ht ih =>
    have heq : (fun x ↦ (Finset.cons a t ha).inf' _ (f · x)) =
        fun x ↦ f a x ⊓ t.inf' ht (f · x) := funext fun x ↦ Finset.inf'_cons ht (f · x)
    rw [heq]
    exact (hf a (Finset.mem_cons_self a t)).min
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma continuous_finset_sup' {ι X : Type*} [TopologicalSpace X] {s : Finset ι}
    (hs : s.Nonempty) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.sup' hs (f · x)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a t ha ht ih =>
    have heq : (fun x ↦ (Finset.cons a t ha).sup' _ (f · x)) =
        fun x ↦ f a x ⊔ t.sup' ht (f · x) := funext fun x ↦ Finset.sup'_cons ht (f · x)
    rw [heq]
    exact (hf a (Finset.mem_cons_self a t)).max
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

@[fun_prop]
theorem continuous_mrkPermSqError (x_star : MRKState n d) :
    Continuous (mrkPermSqError x_star) := by
  unfold mrkPermSqError
  exact continuous_finset_inf' Finset.univ_nonempty _ fun σ _ ↦ continuous_mrkSqError (x_star ∘ σ)

/-- Maximal minimal normalized residual functional:
`g(x) = max_ℓ min_i |M ℓ ⬝ᵥ (x i).ofLp - b ℓ| / ‖M ℓ‖` (and `0` if `m = 0`). -/
noncomputable def mrkMinStepNorm (M : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (x : MRKState n d) : ℝ :=
  if hm : 0 < m then
    Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun ℓ : Fin m ↦
      Finset.univ.inf' Finset.univ_nonempty fun i : Fin (n + 1) ↦ mrkResidual M b x ℓ i
  else 0

theorem mrkMinStepNorm_def (M : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (x : MRKState n d) :
    mrkMinStepNorm M b x =
      if hm : 0 < m then
        Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun ℓ : Fin m ↦
          Finset.univ.inf' Finset.univ_nonempty fun i : Fin (n + 1) ↦ mrkResidual M b x ℓ i
      else 0 := rfl

theorem mrkMinStepNorm_of_pos (hm : 0 < m) (M : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (x : MRKState n d) :
    mrkMinStepNorm M b x =
      Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun ℓ : Fin m ↦
        Finset.univ.inf' Finset.univ_nonempty fun i : Fin (n + 1) ↦ mrkResidual M b x ℓ i :=
  dite_eq_left hm

theorem mrkMinStepNorm_nonneg (M : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (x : MRKState n d) : 0 ≤ mrkMinStepNorm M b x := by
  rw [mrkMinStepNorm_def]
  split_ifs with hm
  · refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ ⟨0, hm⟩))
    exact (Finset.le_inf'_iff _ _).mpr fun i _ ↦ mrkResidual_nonneg M b x ⟨0, hm⟩ i
  · exact le_rfl

@[fun_prop]
theorem continuous_mrkMinStepNorm (M : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ) :
    Continuous (mrkMinStepNorm (n := n) M b) := by
  by_cases hm : 0 < m
  · have heq : mrkMinStepNorm (n := n) M b = fun x ↦
        Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun ℓ : Fin m ↦
          Finset.univ.inf' Finset.univ_nonempty fun i : Fin (n + 1) ↦ mrkResidual M b x ℓ i :=
      funext fun x ↦ mrkMinStepNorm_of_pos hm M b x
    rw [heq]
    refine continuous_finset_sup' _ _ fun ℓ _ ↦ ?_
    exact continuous_finset_inf' Finset.univ_nonempty _ fun i _ ↦ continuous_mrkResidual M b ℓ i
  · have heq : mrkMinStepNorm (n := n) M b = fun _ ↦ 0 := funext fun x ↦ by
      rw [mrkMinStepNorm_def, dite_eq_right hm]
    rw [heq]
    exact continuous_const

/-- Witness characterization for `mrkMinStepNorm`: when `0 < m` and `mrkMinStepNorm M b x > 0`,
there exists a row `ℓ` whose residual under every iterate is at least `mrkMinStepNorm M b x`. -/
theorem exists_forall_le_mrkResidual_of_pos (hm : 0 < m) (M : Matrix (Fin m) (Fin d) ℝ)
    (b : Fin m → ℝ) (x : MRKState n d) :
    ∃ ℓ : Fin m, ∀ i : Fin (n + 1), mrkMinStepNorm M b x ≤ mrkResidual M b x ℓ i := by
  obtain ⟨ℓ, _, hℓmax⟩ := Finset.exists_max_image Finset.univ
    (fun ℓ : Fin m ↦
      Finset.univ.inf' Finset.univ_nonempty fun i : Fin (n + 1) ↦ mrkResidual M b x ℓ i)
    ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  refine ⟨ℓ, fun i ↦ ?_⟩
  rw [mrkMinStepNorm_of_pos hm]
  have hsup : (Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun ℓ' : Fin m ↦
      Finset.univ.inf' Finset.univ_nonempty fun i' : Fin (n + 1) ↦ mrkResidual M b x ℓ' i') ≤
      Finset.univ.inf' Finset.univ_nonempty fun i' : Fin (n + 1) ↦ mrkResidual M b x ℓ i' :=
    Finset.sup'_le _ _ fun ℓ' _ ↦ hℓmax ℓ' (Finset.mem_univ ℓ')
  exact hsup.trans (Finset.inf'_le _ (Finset.mem_univ i))

/-- Deterministic trace evaluation along a finite sequence of row-and-target choices `(ℓ, t)`
starting from initial state `x₀`. -/
noncomputable def mrkTrace (M : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (x₀ : MRKState n d) : List (Fin m × Fin (n + 1)) → MRKState n d
  | [] => x₀
  | p :: seq =>
      let x := mrkTrace M b x₀ seq
      mrkUpdate M b x p.1 (mrkSelectMin M b x p.1) p.2

@[simp, grind =]
theorem mrkTrace_nil (M : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ) (x₀ : MRKState n d) :
    mrkTrace M b x₀ [] = x₀ := rfl

@[simp, grind =]
theorem mrkTrace_cons (M : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ) (x₀ : MRKState n d)
    (p : Fin m × Fin (n + 1)) (seq : List (Fin m × Fin (n + 1))) :
    mrkTrace M b x₀ (p :: seq) =
      let x := mrkTrace M b x₀ seq
      mrkUpdate M b x p.1 (mrkSelectMin M b x p.1) p.2 := rfl

/-- Reachability predicate from `x₀` under finite sequences of MRK updates. -/
def mrkReachable (M : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (x₀ y : MRKState n d) : Prop :=
  ∃ seq : List (Fin m × Fin (n + 1)), mrkTrace M b x₀ seq = y

theorem mrkReachable_self (M : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ) (x₀ : MRKState n d) :
    mrkReachable M b x₀ x₀ :=
  ⟨[], rfl⟩

theorem mrkReachable.step {M : Matrix (Fin m) (Fin d) ℝ} {b : Fin m → ℝ}
    {x₀ x : MRKState n d} (hx : mrkReachable M b x₀ x) (ℓ : Fin m) (t : Fin (n + 1)) :
    mrkReachable M b x₀ (mrkUpdate M b x ℓ (mrkSelectMin M b x ℓ) t) := by
  obtain ⟨seq, rfl⟩ := hx
  exact ⟨(ℓ, t) :: seq, rfl⟩

theorem countable_mrkReachable (M : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (x₀ : MRKState n d) :
    ({y : MRKState n d | mrkReachable M b x₀ y}).Countable := by
  have hsub : {y : MRKState n d | mrkReachable M b x₀ y} =
      Set.range (mrkTrace M b x₀) := by
    ext y; rfl
  rw [hsub]
  exact Set.countable_range _

theorem measurableSet_mrkReachable (M : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (x₀ : MRKState n d) :
    MeasurableSet {y : MRKState n d | mrkReachable M b x₀ y} :=
  (countable_mrkReachable M b x₀).measurableSet

/-- Every coordinate of a reachable state `y` from `x₀` is a relaxed Kaczmarz sequence iterate
starting at `x₀ i`, yielding a uniform norm bound `‖y i‖ ≤ ‖x₀ i‖ + B_max` whenever all rows of
`M` are nonzero. -/
theorem exists_relaxedKaczmarzSeq_of_mrkReachable {M : Matrix (Fin m) (Fin d) ℝ} {b : Fin m → ℝ}
    {x₀ y : MRKState n d} (hy : mrkReachable M b x₀ y) (i : Fin (n + 1)) :
    ∃ steps : List (Fin m × ℝ), (∀ p ∈ steps, p.2 ∈ Set.Icc 0 1) ∧
      y i = Matrix.relaxedKaczmarzSeqApply M b steps (x₀ i) := by
  obtain ⟨seq, rfl⟩ := hy
  induction seq with
  | nil => exact ⟨[], by simp, rfl⟩
  | cons p seq ih =>
    obtain ⟨steps, hsteps, heq⟩ := ih
    set x := mrkTrace M b x₀ seq
    by_cases hi : i = p.2
    · subst hi
      obtain ⟨hα, hupd⟩ := mrkUpdate_apply_self_eq_relaxedKaczmarzStep
        (mrkSelectMin_spec M b x p.1 p.2)
      let α : ℝ := |mrkCoeff M b x p.1 (mrkSelectMin M b x p.1)| / |mrkCoeff M b x p.1 p.2|
      refine ⟨steps ++ [(p.1, α)], fun q hq ↦ ?_, ?_⟩
      · simp only [List.mem_append, List.mem_singleton] at hq
        rcases hq with hq | rfl
        · exact hsteps q hq
        · exact hα
      · rw [mrkTrace_cons, hupd, heq, Matrix.relaxedKaczmarzSeqApply_concat]
    · refine ⟨steps, hsteps, ?_⟩
      rw [mrkTrace_cons, mrkUpdate_apply_ne M b x p.1 (mrkSelectMin M b x p.1) p.2 i hi, heq]

/-- Uniform global iterate norm bound along all finite MRK update trajectories from `x₀` when all
rows of `M` are nonzero. -/
theorem exists_norm_bound_of_mrkReachable {M : Matrix (Fin m) (Fin d) ℝ}
    (hM : ∀ ℓ : Fin m, M ℓ ≠ 0) (b : Fin m → ℝ) (x₀ : MRKState n d) :
    ∃ D : ℝ, 0 < D ∧ ∀ y : MRKState n d, mrkReachable M b x₀ y →
      ∀ i : Fin (n + 1), ‖y i‖ ≤ D := by
  obtain ⟨B_max, hB_nn, hB⟩ := Matrix.norm_kaczmarzSeqApply_le_of_contraction M hM b
  let A : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i : Fin (n + 1) ↦ ‖x₀ i‖
  have hA_nn : 0 ≤ A := (norm_nonneg _).trans (Finset.le_sup' (fun i ↦ ‖x₀ i‖)
    (Finset.mem_univ (0 : Fin (n + 1))))
  let D : ℝ := A + B_max + 1
  refine ⟨D, by linarith, fun y hy i ↦ ?_⟩
  obtain ⟨steps, hsteps, heq⟩ := exists_relaxedKaczmarzSeq_of_mrkReachable hy i
  obtain ⟨R, _, hR⟩ := Matrix.exists_sublist_norm_relaxedKaczmarzSeqApply_le M b steps hsteps (x₀ i)
  have hle_A : ‖x₀ i‖ ≤ A := Finset.le_sup' (fun j ↦ ‖x₀ j‖) (Finset.mem_univ i)
  calc ‖y i‖
      = ‖Matrix.relaxedKaczmarzSeqApply M b steps (x₀ i)‖ := by rw [heq]
    _ ≤ ‖Matrix.kaczmarzSeqApply M b R (x₀ i)‖ := hR
    _ ≤ ‖x₀ i‖ + B_max := hB R (x₀ i)
    _ ≤ D := by dsimp only [D]; linarith

/-- Forward invariance of `mrkReachable` along the Markov chain path law `mrkPathLaw`:
for every time `k`, `ω k` is almost surely reachable from `x₀`. -/
theorem ae_mrkReachable_mrkPathLaw (M : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (D : PMF (Fin m)) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (x₀ : MRKState n d) (k : ℕ) :
    ∀ᵐ ω ∂(mrkPathLaw M b D r hr0 hr1 x₀), mrkReachable M b x₀ (ω k) := by
  set Rset : Set (MRKState n d) := {y | mrkReachable M b x₀ y}
  have hRset : MeasurableSet Rset := measurableSet_mrkReachable M b x₀
  suffices hnull : ((mrkPathLaw M b D r hr0 hr1 x₀).map fun ω ↦ ω k) Rsetᶜ = 0 by
    have hpre : ((fun ω : ℕ → MRKState n d ↦ ω k) ⁻¹' Rsetᶜ) =
        {ω : ℕ → MRKState n d | ¬ mrkReachable M b x₀ (ω k)} := rfl
    rw [Measure.map_apply (measurable_pi_apply k) hRset.compl, hpre] at hnull
    exact ae_iff.mpr hnull
  induction k with
  | zero =>
    rw [mrkPathLaw_def, markovChainLaw_map_eval_zero, Measure.dirac_apply' _ hRset.compl]
    simp [Rset, mrkReachable_self]
  | succ k ih =>
    rw [mrkPathLaw_def, markovChainLaw_map_eval_succ,
      Measure.bind_apply hRset.compl (mrkKernel (n := n) M b D r hr0 hr1).aemeasurable]
    have hstep_null : ∀ x ∈ Rset, mrkKernel M b D r hr0 hr1 x Rsetᶜ = 0 := by
      intro x hx
      rw [mrkKernel_eq_sum, Measure.sum_apply _ hRset.compl, tsum_fintype]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hRset.compl]
      have hx' : mrkReachable M b x₀ x := hx
      have hmem : mrkUpdate M b x p.1 (mrkSelectMin M b x p.1) p.2 ∈ Rset := hx'.step p.1 p.2
      simp [hmem]
    have hcongr : (fun x ↦ mrkKernel M b D r hr0 hr1 x Rsetᶜ) =ᵐ[
        ((markovChainLaw (Measure.dirac x₀) (mrkKernel M b D r hr0 hr1)).map fun ω ↦ ω k)]
        (fun _ ↦ (0 : ℝ≥0∞)) := by
      change ∀ᵐ x ∂_, mrkKernel M b D r hr0 hr1 x Rsetᶜ = 0
      rw [ae_iff]
      refine measure_mono_null (fun x hx ↦ ?_) ih
      by_contra hmem
      exact hx (hstep_null x (Set.notMem_compl_iff.mp hmem))
    rw [lintegral_congr_ae hcongr, lintegral_zero]

/-- Almost sure uniform bound and integrability of `mrkSqError x_star (ω k)` under `mrkPathLaw`
for all `k : ℕ` when all rows of `M` are nonzero. -/
theorem integrable_mrkSqError_mrkPathLaw {M : Matrix (Fin m) (Fin d) ℝ}
    (hM : ∀ ℓ : Fin m, M ℓ ≠ 0) (b : Fin m → ℝ) (D : PMF (Fin m)) (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (x_star x₀ : MRKState n d) (k : ℕ) :
    Integrable (fun ω ↦ mrkSqError x_star (ω k)) (mrkPathLaw M b D r hr0 hr1 x₀) := by
  obtain ⟨D_bd, _, hD_bd⟩ := exists_norm_bound_of_mrkReachable hM b x₀
  let C_x : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i : Fin (n + 1) ↦ ‖x_star i‖
  let B_err : ℝ := (n + 1 : ℝ) * (D_bd + C_x) ^ 2
  have hm : AEStronglyMeasurable (fun ω ↦ mrkSqError x_star (ω k))
      (mrkPathLaw M b D r hr0 hr1 x₀) :=
    ((measurable_mrkSqError x_star).comp (measurable_pi_apply k)).aestronglyMeasurable
  refine Integrable.of_bound hm B_err ?_
  filter_upwards [ae_mrkReachable_mrkPathLaw M b D r hr0 hr1 x₀ k] with ω hω
  rw [Real.norm_of_nonneg (mrkSqError_nonneg x_star (ω k)), mrkSqError_def]
  have hterm : ∀ i : Fin (n + 1), ‖ω k i - x_star i‖ ^ 2 ≤ (D_bd + C_x) ^ 2 := fun i ↦ by
    have htri : ‖ω k i - x_star i‖ ≤ D_bd + C_x := by
      refine (norm_sub_le (ω k i) (x_star i)).trans ?_
      exact add_le_add (hD_bd (ω k) hω i) (Finset.le_sup' (fun j ↦ ‖x_star j‖) (Finset.mem_univ i))
    exact pow_le_pow_left₀ (norm_nonneg _) htri 2
  calc ∑ i : Fin (n + 1), ‖ω k i - x_star i‖ ^ 2
      ≤ ∑ _i : Fin (n + 1), (D_bd + C_x) ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = B_err := by simp [B_err]

end ErrorAndReachability

end Papers.arxiv_2212_03962
