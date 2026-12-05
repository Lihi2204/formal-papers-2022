module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nana Dikhaminjia, Jemal Rogava, Mikheil
   Tsiklauri, "Parallel Type Decomposition Scheme for Quasi-Linear Abstract Hyperbolic
   Equation", arXiv:2202.12381, https://arxiv.org/abs/2202.12381, DOI:
   https://doi.org/10.1515/gmj-2022-2176. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnboundedOperator.PositiveDiagonal
public import Papers.arxiv_2202_12381.LinearCauchy
public import Papers.arxiv_2202_12381.SolutionError
public import Papers.arxiv_2202_12381.DerivativeError

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Infinite-Dimensional Non-Vacuity Witness on $\ell^2(\mathbb{N}, \mathbb{R})$

This module constructs an explicit, genuinely infinite-dimensional and nonlinear witness Cauchy
problem on `lp (fun _ : ℕ ↦ ℝ) 2` for
*Parallel Type Decomposition Scheme for Quasi-Linear Abstract Hyperbolic Equation*
(`arXiv:2202.12381v1`) by N. Dikhaminjia, J. Rogava, and M. Tsiklauri, and verifies jointly that:

* the unbounded real-diagonal operator `witnessA` satisfies strict domain separation
  `D(witnessA) < D(witnessA^{1/2}) < ⊤` together with the two-term elliptic splitting
  `witnessA = witnessAj 0 + witnessAj 1`,
* the nonlinearity `witnessM x = lp.single 2 0 (Real.sin (x 0))` is genuinely nonlinear and
  globally `1`-Lipschitz,
* the smooth trajectory `witnessSol t = (t ^ 2 + 1) • witnessPhi0` is a classical solution of the
  quasi-linear Cauchy problem (and of the associated linear problem when `M = 0`),
* the recursively defined sequence `witnessSchemeSeq` satisfies the parallel decomposition scheme
  for every mesh parameter `n ≥ 1`, and
* all five main theorems (`remark_two_one`, `theorem_three_one`, `result_two_two`,
  `theorem_six_one`, and `result_two`) apply jointly on this common witness.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2202_12381

open scoped ENNReal

/-! ### 1. Concrete Witness Problem on $\ell^2(\mathbb{N}, \mathbb{R})$ -/

/-- Canonical infinite-dimensional real Hilbert space `ℓ²(ℕ, ℝ)` for the joint witness. -/
abbrev witnessH : Type := lp (fun _ : ℕ ↦ ℝ) 2

/-- Unbounded positive-definite diagonal operator `(witnessA x)_n = 3 (n + 1) x_n`. -/
noncomputable def witnessA : witnessH →ₗ.[ℝ] witnessH :=
  LinearPMap.lpRealDiagOp (fun n : ℕ ↦ 3 * ((n + 1 : ℕ) : ℝ))

theorem witnessA_def :
    witnessA = LinearPMap.lpRealDiagOp (fun n : ℕ ↦ 3 * ((n + 1 : ℕ) : ℝ)) := by rfl

/-- Two-term positive-definite diagonal splitting `A_0 = diag(n + 1)`, `A_1 = diag(2(n + 1))`. -/
noncomputable def witnessAj : Fin 2 → witnessH →ₗ.[ℝ] witnessH :=
  ![LinearPMap.lpRealDiagOp (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)),
    LinearPMap.lpRealDiagOp (fun n : ℕ ↦ 2 * ((n + 1 : ℕ) : ℝ))]

theorem witnessAj_def :
    witnessAj = ![LinearPMap.lpRealDiagOp (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)),
      LinearPMap.lpRealDiagOp (fun n : ℕ ↦ 2 * ((n + 1 : ℕ) : ℝ))] := by rfl

/-- Splitting weights `η = (1 / 3, 2 / 3)`. -/
noncomputable def witnessEta : Fin 2 → ℝ := ![1 / 3, 2 / 3]

theorem witnessEta_def : witnessEta = ![1 / 3, 2 / 3] := by rfl

/-- Initial position `φ₀ = e₀ ∈ D(witnessA)`. -/
noncomputable def witnessPhi0 : witnessH := lp.single 2 0 (1 : ℝ)

theorem witnessPhi0_def : witnessPhi0 = lp.single 2 0 (1 : ℝ) := by rfl

/-- Initial velocity `φ₁ = 0 ∈ D(witnessA^{1/2})`. -/
noncomputable def witnessPhi1 : witnessH := 0

theorem witnessPhi1_def : witnessPhi1 = (0 : witnessH) := by rfl

/-- Genuinely nonlinear `1`-Lipschitz operator `M(x) = sin(x₀) e₀` on `ℓ²(ℕ, ℝ)`. -/
noncomputable def witnessM (x : witnessH) : witnessH :=
  lp.single 2 0 (Real.sin (x 0))

theorem witnessM_def : witnessM = fun x : witnessH ↦ lp.single 2 0 (Real.sin (x 0)) := by rfl

@[simp]
theorem witnessM_apply (x : witnessH) :
    witnessM x = lp.single 2 0 (Real.sin (x 0)) := by rfl

/-- Exact smooth solution `u(t) = (t² + 1) e₀` on `[0, 1]`. -/
noncomputable def witnessSol (t : ℝ) : witnessH :=
  (t ^ 2 + 1) • witnessPhi0

theorem witnessSol_def : witnessSol = fun t : ℝ ↦ (t ^ 2 + 1) • witnessPhi0 := by rfl

@[simp]
theorem witnessSol_apply (t : ℝ) : witnessSol t = (t ^ 2 + 1) • witnessPhi0 := by rfl

/-- Quasi-linear forcing `f(t) = (2 + 3(t² + 1) + sin(t² + 1)) e₀` matching `u'' + A u + M(u)`. -/
noncomputable def witnessForcing (t : ℝ) : witnessH :=
  (2 + 3 * (t ^ 2 + 1) + Real.sin (t ^ 2 + 1)) • witnessPhi0

theorem witnessForcing_def :
    witnessForcing = fun t : ℝ ↦ (2 + 3 * (t ^ 2 + 1) + Real.sin (t ^ 2 + 1)) • witnessPhi0 := by
  rfl

@[simp]
theorem witnessForcing_apply (t : ℝ) :
    witnessForcing t = (2 + 3 * (t ^ 2 + 1) + Real.sin (t ^ 2 + 1)) • witnessPhi0 := by rfl

/-- Linear forcing `f₀(t) = (2 + 3(t² + 1)) e₀` matching `u'' + A u`. -/
noncomputable def witnessLinearForcing (t : ℝ) : witnessH :=
  (2 + 3 * (t ^ 2 + 1)) • witnessPhi0

theorem witnessLinearForcing_def :
    witnessLinearForcing = fun t : ℝ ↦ (2 + 3 * (t ^ 2 + 1)) • witnessPhi0 := by rfl

@[simp]
theorem witnessLinearForcing_apply (t : ℝ) :
    witnessLinearForcing t = (2 + 3 * (t ^ 2 + 1)) • witnessPhi0 := by rfl

/-! ### 2. Recursive Construction of the Discrete Parallel Scheme Sequence -/

section SchemeSequence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private noncomputable def witnessSchemePair {m : ℕ} (Aj : Fin m → H →ₗ.[ℝ] H) (η : Fin m → ℝ)
    (M : H → H) (f : ℝ → H) (φ₀ φ₁ : H) (T : ℝ) (n : ℕ) : ℕ → H × H :=
  Nat.rec (φ₀, φ₀ + tau T n • φ₁) fun k p ↦
    (p.2, ∑ j : Fin m, (η j) • schemeSj Aj η (tau T n) j
      ((2 : ℝ) • p.2 - p.1 +
        if j.1 = 0 then (tau T n ^ 2 * (η j)⁻¹) • (f (gridPt T n (k + 1)) - M p.2) else 0))

/-- Recursively constructed discrete sequence `v_k` satisfying the parallel decomposition scheme
with initial data `v₀ = φ₀` and `v₁ = φ₀ + τ φ₁`. -/
noncomputable def witnessSchemeSeq {m : ℕ} (Aj : Fin m → H →ₗ.[ℝ] H) (η : Fin m → ℝ)
    (M : H → H) (f : ℝ → H) (φ₀ φ₁ : H) (T : ℝ) (n : ℕ) (k : ℕ) : H :=
  (witnessSchemePair Aj η M f φ₀ φ₁ T n k).1

theorem witnessSchemeSeq_def {m : ℕ} (Aj : Fin m → H →ₗ.[ℝ] H) (η : Fin m → ℝ)
    (M : H → H) (f : ℝ → H) (φ₀ φ₁ : H) (T : ℝ) (n : ℕ) :
    witnessSchemeSeq Aj η M f φ₀ φ₁ T n = fun k ↦
      (Nat.rec (motive := fun _ ↦ H × H) (φ₀, φ₀ + tau T n • φ₁)
        (fun k p ↦ (p.2, ∑ j : Fin m, (η j) • schemeSj Aj η (tau T n) j
          ((2 : ℝ) • p.2 - p.1 +
            if j.1 = 0 then (tau T n ^ 2 * (η j)⁻¹) • (f (gridPt T n (k + 1)) - M p.2)
            else 0))) k).1 := by
  rfl

@[simp]
theorem witnessSchemeSeq_zero {m : ℕ} (Aj : Fin m → H →ₗ.[ℝ] H) (η : Fin m → ℝ)
    (M : H → H) (f : ℝ → H) (φ₀ φ₁ : H) (T : ℝ) (n : ℕ) :
    witnessSchemeSeq Aj η M f φ₀ φ₁ T n 0 = φ₀ := by rfl

@[simp]
theorem witnessSchemeSeq_one {m : ℕ} (Aj : Fin m → H →ₗ.[ℝ] H) (η : Fin m → ℝ)
    (M : H → H) (f : ℝ → H) (φ₀ φ₁ : H) (T : ℝ) (n : ℕ) :
    witnessSchemeSeq Aj η M f φ₀ φ₁ T n 1 = φ₀ + tau T n • φ₁ := by rfl

/-- `witnessSchemeSeq` satisfies the full parallel decomposition scheme for every `n ≥ 1`. -/
theorem witnessSchemeSeq_isParallelScheme {m : ℕ} (Aj : Fin m → H →ₗ.[ℝ] H) (η : Fin m → ℝ)
    (M : H → H) (f : ℝ → H) (φ₀ φ₁ : H) (T : ℝ) :
    ∀ n : ℕ, 1 ≤ n →
      IsParallelScheme Aj η M f φ₀ φ₁ T n (witnessSchemeSeq Aj η M f φ₀ φ₁ T n) := by
  intro n _
  rw [isParallelScheme_iff, isParallelSchemeInit_iff, isParallelSchemeRec_iff]
  refine ⟨⟨rfl, rfl⟩, fun k hk1 _ ↦ ?_⟩
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk1
  rw [isParallelSchemeStep_iff]
  dsimp only [witnessSchemeSeq, witnessSchemePair]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [schemeLocalSol_def]
  simp only [Nat.add_sub_cancel]
  rfl

end SchemeSequence

/-! ### 3. Verification of Operator, Nonlinearity, and Solution Hypotheses -/

private lemma norm_witnessPhi0 : ‖witnessPhi0‖ = 1 := by
  rw [witnessPhi0_def, lp.norm_single (by norm_num), norm_one]

private lemma witnessPhi0_apply_zero : witnessPhi0 0 = 1 := by
  rw [witnessPhi0_def, lp.single_apply, Pi.single_eq_same]

private lemma lp_single_zero_eq_smul (c : ℝ) :
    lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 c = c • witnessPhi0 := by
  ext i
  rw [witnessPhi0_def, lp.coeFn_smul, Pi.smul_apply, lp.single_apply, lp.single_apply,
    Pi.single_apply, Pi.single_apply]
  split_ifs <;> simp

private lemma witnessPhi0_mem_domain : witnessPhi0 ∈ witnessA.domain := by
  rw [witnessPhi0_def, witnessA_def]
  exact LinearPMap.lp_single_mem_lpRealDiagOp_domain (𝕜 := ℝ) _ 0 (1 : ℝ)

private lemma witnessA_apply_smul_phi0 (c : ℝ) (hm : c • witnessPhi0 ∈ witnessA.domain) :
    witnessA ⟨c • witnessPhi0, hm⟩ = (3 * c) • witnessPhi0 := by
  have heq : (⟨c • witnessPhi0, hm⟩ : witnessA.domain) =
      c • ⟨witnessPhi0, witnessPhi0_mem_domain⟩ :=
    Subtype.ext rfl
  rw [heq, witnessA.map_smul]
  have h0 : witnessA ⟨witnessPhi0, witnessPhi0_mem_domain⟩ = (3 : ℝ) • witnessPhi0 := by
    have hsub : witnessA ⟨witnessPhi0, witnessPhi0_mem_domain⟩ =
        LinearPMap.lpRealDiagOp (𝕜 := ℝ) (fun n : ℕ ↦ 3 * ((n + 1 : ℕ) : ℝ))
          ⟨lp.single 2 0 (1 : ℝ),
            LinearPMap.lp_single_mem_lpRealDiagOp_domain (𝕜 := ℝ) _ 0 (1 : ℝ)⟩ := rfl
    rw [hsub, LinearPMap.lpRealDiagOp_apply_single, witnessPhi0_def]
    norm_num
  rw [h0, smul_smul]
  ring_nf

/-- Strict domain separation `D(witnessA) < D(witnessA^{1/2}) < ⊤`: `witnessA` is genuinely
unbounded on `ℓ²(ℕ, ℝ)`. -/
theorem witnessA_strict_domain_separation :
    witnessA.domain < (LinearPMap.posDefSqrt witnessA).domain ∧
      (LinearPMap.posDefSqrt witnessA).domain < ⊤ := by
  rw [witnessA_def]
  refine LinearPMap.nat_lpRealDiagOp_strict_domain_separation
    (fun n : ℕ ↦ 3 * ((n + 1 : ℕ) : ℝ)) (α := 3) (by norm_num)
    (fun n ↦ by
      have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      linarith)
    fun R ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_gt R
  refine ⟨n, ?_⟩
  have h1 : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- `witnessA` admits the positive-definite self-adjoint splitting `witnessAj` with lower bounds
`α = 3` and `αj = ![1, 2]`. -/
theorem witness_isEllipticSplitting :
    IsEllipticSplitting witnessA 3 witnessAj ![1, 2] := by
  let d₁ : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ)
  let d₂ : ℕ → ℝ := fun n ↦ 2 * ((n + 1 : ℕ) : ℝ)
  let d : ℕ → ℝ := fun n ↦ 3 * ((n + 1 : ℕ) : ℝ)
  have hbd₁ : ∀ n, (1 : ℝ) ≤ d₁ n := fun n ↦ by dsimp [d₁]; exact_mod_cast Nat.succ_pos n
  have hbd₂ : ∀ n, (2 : ℝ) ≤ d₂ n := fun n ↦ by dsimp [d₂, d₁]; linarith [hbd₁ n]
  have hbd : ∀ n, (3 : ℝ) ≤ d n := fun n ↦ by dsimp [d, d₁]; linarith [hbd₁ n]
  have hsplit : witnessA = ∑ j : Fin 2, witnessAj j := by
    rw [Fin.sum_univ_two, witnessA_def, witnessAj_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    refine LinearPMap.ext ?_ fun x hx hy ↦ ?_
    · ext g
      rw [LinearPMap.add_domain, Submodule.mem_inf,
        LinearPMap.mem_lpRealDiagOp_domain_iff_summable,
        LinearPMap.mem_lpRealDiagOp_domain_iff_summable,
        LinearPMap.mem_lpRealDiagOp_domain_iff_summable]
      exact ⟨fun hg ↦ ⟨hg.of_nonneg_of_le (fun _ ↦ by positivity) fun i ↦ by
            nlinarith [sq_nonneg ‖g i‖],
          hg.of_nonneg_of_le (fun _ ↦ by positivity) fun i ↦ by
            nlinarith [sq_nonneg ‖g i‖]⟩,
        fun ⟨h1, _⟩ ↦ by
          simpa only [show (fun i ↦ (3 * ((i + 1 : ℕ) : ℝ)) ^ 2 * ‖g i‖ ^ 2) =
              fun i ↦ 9 * (((i + 1 : ℕ) : ℝ) ^ 2 * ‖g i‖ ^ 2) by ext i; ring] using
            h1.mul_left 9⟩
    · ext i
      rw [LinearPMap.add_domain] at hy
      change (LinearPMap.lpRealDiagOp (𝕜 := ℝ) d ⟨x, hx⟩ : witnessH) i =
        ((LinearPMap.lpRealDiagOp (𝕜 := ℝ) d₁ + LinearPMap.lpRealDiagOp (𝕜 := ℝ) d₂)
          ⟨x, hy⟩ : witnessH) i
      rw [LinearPMap.add_apply (LinearPMap.lpRealDiagOp (𝕜 := ℝ) d₁) _ ⟨x, hy⟩, lp.coeFn_add,
        Pi.add_apply]
      simp_rw [LinearPMap.lpRealDiagOp_apply_coord]
      dsimp [d, d₁, d₂]
      ring
  rw [isEllipticSplitting_iff]
  refine ⟨by norm_num, ?_, ?_, by norm_num, fun j ↦ ?_, hsplit⟩
  · rw [witnessA_def]
    exact LinearPMap.isSelfAdjoint_lpRealDiagOp d hbd
  · rw [witnessA_def]
    exact LinearPMap.hasLowerBound_lpRealDiagOp d hbd
  · fin_cases j
    · rw [witnessAj_def]
      exact ⟨LinearPMap.isSelfAdjoint_lpRealDiagOp d₁ hbd₁,
        LinearPMap.hasLowerBound_lpRealDiagOp d₁ hbd₁, by norm_num⟩
    · rw [witnessAj_def]
      exact ⟨LinearPMap.isSelfAdjoint_lpRealDiagOp d₂ hbd₂,
        LinearPMap.hasLowerBound_lpRealDiagOp d₂ hbd₂, by norm_num⟩

/-- `witnessEta = ![1 / 3, 2 / 3]` satisfies `IsSchemeWeights`. -/
theorem witnessEta_isSchemeWeights : IsSchemeWeights witnessEta := by
  rw [isSchemeWeights_iff]
  refine ⟨fun j ↦ ?_, ?_⟩
  · fin_cases j <;> norm_num [witnessEta_def]
  · rw [Fin.sum_univ_two]
    norm_num [witnessEta_def]

/-- `witnessM` is globally `1`-Lipschitz on `ℓ²(ℕ, ℝ)`. -/
theorem witnessM_isOpLipschitz : IsOpLipschitz witnessM 1 := by
  rw [isOpLipschitz_iff]
  refine ⟨zero_lt_one, fun u v ↦ ?_⟩
  have hsub : witnessM u - witnessM v =
      lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (Real.sin (u 0) - Real.sin (v 0)) := by
    rw [witnessM_apply, witnessM_apply, lp_single_zero_eq_smul, lp_single_zero_eq_smul,
      lp_single_zero_eq_smul, ← sub_smul]
  rw [hsub, lp.norm_single (by norm_num), Real.norm_eq_abs, one_mul]
  calc |Real.sin (u 0) - Real.sin (v 0)|
      ≤ |u 0 - v 0| := Real.abs_sin_sub_sin_le (u 0) (v 0)
    _ = ‖(u - v) 0‖ := by rw [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs]
    _ ≤ ‖u - v‖ := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (u - v) 0

/-- `witnessM` is genuinely nonlinear: `M(2 φ₀) ≠ 2 M(φ₀)`. -/
theorem witnessM_nonlinear :
    witnessM ((2 : ℝ) • witnessPhi0) ≠ (2 : ℝ) • witnessM witnessPhi0 := by
  intro heq
  have h0 := congrArg (fun x : witnessH ↦ x 0) heq
  simp only [witnessM_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply,
    Pi.single_eq_same, witnessPhi0_apply_zero, mul_one] at h0
  have hsin_pos : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])
  have hsin2 : Real.sin 2 = 2 * Real.sin 1 * Real.cos 1 := by
    simpa [two_mul] using Real.sin_two_mul (1 : ℝ)
  rw [hsin2] at h0
  have hcos1 : Real.cos 1 = 1 := by nlinarith
  have hpyth := Real.sin_sq_add_cos_sq 1
  rw [hcos1] at hpyth
  nlinarith

private lemma witnessSol_mem_domain (t : ℝ) : witnessSol t ∈ witnessA.domain := by
  rw [witnessSol_apply]
  exact witnessA.domain.smul_mem _ witnessPhi0_mem_domain

private lemma witnessSol_hasDerivAt (t : ℝ) :
    HasDerivAt witnessSol ((2 * t) • witnessPhi0) t := by
  have hd : HasDerivAt (fun s : ℝ ↦ s ^ 2 + 1) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).add_const (1 : ℝ)
  exact hd.smul_const witnessPhi0

private lemma witnessSol_deriv_hasDerivAt (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (2 * s) • witnessPhi0) ((2 : ℝ) • witnessPhi0) t := by
  have hd : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
    simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
  exact hd.smul_const witnessPhi0

/-- `witnessSol` is a classical solution of the nonlinear witness Cauchy problem on `[0, 1]`. -/
theorem witnessSol_isClassicalHyperbolicSolution :
    IsClassicalHyperbolicSolution witnessA witnessM witnessForcing witnessPhi0 witnessPhi1 1
      witnessSol := by
  rw [isClassicalHyperbolicSolution_iff]
  refine ⟨fun t ↦ (2 * t) • witnessPhi0, fun _ ↦ (2 : ℝ) • witnessPhi0,
    fun t ↦ (3 * (t ^ 2 + 1)) • witnessPhi0,
    ((continuous_const.mul continuous_id).smul continuous_const).continuousOn, continuousOn_const,
    ((continuous_const.mul ((continuous_pow 2).add continuous_const)).smul
      continuous_const).continuousOn,
    (witnessM_isOpLipschitz.continuous.comp
      (((continuous_pow 2).add continuous_const).smul continuous_const)).continuousOn,
    by simp [witnessSol_apply], by simp [witnessPhi1_def], fun t _ ↦ ?_⟩
  refine ⟨witnessSol_mem_domain t, (witnessSol_hasDerivAt t).hasDerivWithinAt,
    (witnessSol_deriv_hasDerivAt t).hasDerivWithinAt,
    witnessA_apply_smul_phi0 (t ^ 2 + 1) (witnessSol_mem_domain t), ?_⟩
  have hMval : witnessM (witnessSol t) = Real.sin (t ^ 2 + 1) • witnessPhi0 := by
    rw [witnessM_apply, witnessSol_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      witnessPhi0_apply_zero, mul_one, lp_single_zero_eq_smul]
  rw [hMval, witnessForcing_apply, ← add_smul, ← add_smul]

/-- `witnessSol` is also a classical solution of the linear witness Cauchy problem (`M = 0`)
with forcing `witnessLinearForcing` on `[0, 1]`. -/
theorem witnessSol_isClassicalLinearSolution :
    IsClassicalHyperbolicSolution witnessA 0 witnessLinearForcing witnessPhi0 witnessPhi1 1
      witnessSol := by
  rw [isClassicalHyperbolicSolution_iff]
  refine ⟨fun t ↦ (2 * t) • witnessPhi0, fun _ ↦ (2 : ℝ) • witnessPhi0,
    fun t ↦ (3 * (t ^ 2 + 1)) • witnessPhi0,
    ((continuous_const.mul continuous_id).smul continuous_const).continuousOn, continuousOn_const,
    ((continuous_const.mul ((continuous_pow 2).add continuous_const)).smul
      continuous_const).continuousOn, continuousOn_const,
    by simp [witnessSol_apply], by simp [witnessPhi1_def], fun t _ ↦ ?_⟩
  refine ⟨witnessSol_mem_domain t, (witnessSol_hasDerivAt t).hasDerivWithinAt,
    (witnessSol_deriv_hasDerivAt t).hasDerivWithinAt,
    witnessA_apply_smul_phi0 (t ^ 2 + 1) (witnessSol_mem_domain t), ?_⟩
  simp only [Pi.zero_apply, add_zero, witnessLinearForcing_apply, ← add_smul]

private lemma abs_sq_sub_sq_le_two_mul {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |s ^ 2 - t ^ 2| ≤ 2 * |s - t| := by
  rw [show s ^ 2 - t ^ 2 = (s + t) * (s - t) by ring, abs_mul,
    abs_of_nonneg (by linarith [hs.1, ht.1])]
  exact mul_le_mul_of_nonneg_right (by linarith [hs.2, ht.2]) (abs_nonneg _)

private lemma witnessForcing_lipschitz :
    ∃ Lf : ℝ, 0 ≤ Lf ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖witnessForcing s - witnessForcing t‖ ≤ Lf * |s - t| ^ (1 : ℝ) := by
  refine ⟨8, by norm_num, fun s hs t ht ↦ ?_⟩
  rw [witnessForcing_apply, witnessForcing_apply, ← sub_smul, norm_smul, norm_witnessPhi0, mul_one,
    Real.norm_eq_abs, Real.rpow_one]
  have hsq := abs_sq_sub_sq_le_two_mul hs ht
  have hsin : |Real.sin (s ^ 2 + 1) - Real.sin (t ^ 2 + 1)| ≤ 2 * |s - t| :=
    (Real.abs_sin_sub_sin_le _ _).trans (by simpa [add_sub_add_right_eq_sub] using hsq)
  have hdiff : (2 + 3 * (s ^ 2 + 1) + Real.sin (s ^ 2 + 1)) -
      (2 + 3 * (t ^ 2 + 1) + Real.sin (t ^ 2 + 1)) =
      3 * (s ^ 2 - t ^ 2) + (Real.sin (s ^ 2 + 1) - Real.sin (t ^ 2 + 1)) := by ring
  rw [hdiff]
  calc |3 * (s ^ 2 - t ^ 2) + (Real.sin (s ^ 2 + 1) - Real.sin (t ^ 2 + 1))|
      ≤ |3 * (s ^ 2 - t ^ 2)| + |Real.sin (s ^ 2 + 1) - Real.sin (t ^ 2 + 1)| := abs_add_le _ _
    _ = 3 * |s ^ 2 - t ^ 2| + |Real.sin (s ^ 2 + 1) - Real.sin (t ^ 2 + 1)| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    _ ≤ 3 * (2 * |s - t|) + 2 * |s - t| := add_le_add (by linarith) hsin
    _ = 8 * |s - t| := by ring

private lemma witnessSol_applySqrtA_lipschitz :
    ∃ Lu : ℝ, 0 ≤ Lu ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖solApplySqrtA witnessA witnessSol s - solApplySqrtA witnessA witnessSol t‖ ≤
        Lu * |s - t| ^ (1 : ℝ) := by
  have hs := witness_isEllipticSplitting
  have hu := witnessSol_isClassicalHyperbolicSolution
  refine ⟨‖LinearPMap.posDefInvSqrt witnessA‖ * 6, by positivity, fun s hs_m t ht_m ↦ ?_⟩
  rw [solApplySqrtA_def, solApplySqrtA_def,
    sqrtApplyOrZero_eq_posDefInvSqrt_apply hs.isSelfAdjoint_A hs.hasLowerBound_A hs.alpha_pos
      (hu.mem_domain hs_m),
    sqrtApplyOrZero_eq_posDefInvSqrt_apply hs.isSelfAdjoint_A hs.hasLowerBound_A hs.alpha_pos
      (hu.mem_domain ht_m),
    ← map_sub, Real.rpow_one]
  have hA_eq : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      opApplyOrZero witnessA (witnessSol r) = (3 * (r ^ 2 + 1)) • witnessPhi0 := fun r hr ↦ by
    rw [opApplyOrZero_of_mem (hu.mem_domain hr)]
    exact witnessA_apply_smul_phi0 (r ^ 2 + 1) (hu.mem_domain hr)
  rw [hA_eq s hs_m, hA_eq t ht_m, ← sub_smul]
  calc ‖LinearPMap.posDefInvSqrt witnessA ((3 * (s ^ 2 + 1) - 3 * (t ^ 2 + 1)) • witnessPhi0)‖
      ≤ ‖LinearPMap.posDefInvSqrt witnessA‖ *
          ‖(3 * (s ^ 2 + 1) - 3 * (t ^ 2 + 1)) • witnessPhi0‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = ‖LinearPMap.posDefInvSqrt witnessA‖ * (3 * |s ^ 2 - t ^ 2|) := by
        rw [norm_smul, norm_witnessPhi0, mul_one, Real.norm_eq_abs,
          show 3 * (s ^ 2 + 1) - 3 * (t ^ 2 + 1) = 3 * (s ^ 2 - t ^ 2) by ring,
          abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    _ ≤ ‖LinearPMap.posDefInvSqrt witnessA‖ * (3 * (2 * |s - t|)) :=
        mul_le_mul_of_nonneg_left (by linarith [abs_sq_sub_sq_le_two_mul hs_m ht_m])
          (norm_nonneg _)
    _ = ‖LinearPMap.posDefInvSqrt witnessA‖ * 6 * |s - t| := by ring

private lemma witnessSol_secondDeriv_lipschitz :
    ∃ Lu2 : ℝ, 0 ≤ Lu2 ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖solSecondDeriv 1 witnessSol s - solSecondDeriv 1 witnessSol t‖ ≤
        Lu2 * |s - t| ^ (1 : ℝ) := by
  have hdiff := uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1)
  have hd1 : Set.EqOn (solDeriv 1 witnessSol) (fun r ↦ (2 * r) • witnessPhi0) (Set.Icc 0 1) :=
    fun r hr ↦ by
      rw [solDeriv_def]
      exact (witnessSol_hasDerivAt r).hasDerivWithinAt.derivWithin (hdiff r hr)
  have hd2 : ∀ r ∈ Set.Icc (0 : ℝ) 1, solSecondDeriv 1 witnessSol r = (2 : ℝ) • witnessPhi0 :=
    fun r hr ↦ by
      rw [solSecondDeriv_def]
      exact ((witnessSol_deriv_hasDerivAt r).hasDerivWithinAt.congr
        (fun _ hx ↦ hd1 hx) (hd1 hr)).derivWithin (hdiff r hr)
  refine ⟨0, le_rfl, fun s hs t ht ↦ ?_⟩
  rw [hd2 s hs, hd2 t ht, sub_self, norm_zero, zero_mul]

/-! ### 4. Joint Non-Vacuity Theorem Across All Five Main Results -/

/-- Joint intended-domain non-vacuity witness on `ℓ²(ℕ, ℝ)`: strict unboundedness
`D(witnessA) < D(witnessA^{1/2}) < ⊤`, elliptic splitting, scheme weights, genuine nonlinearity
with `1`-Lipschitz bound, classical solution, recursive discrete scheme sequence, and simultaneous
application of `result_two_two`, `result_two`, `theorem_three_one`, `theorem_six_one`, and
`remark_two_one` on the exact same witness objects. -/
theorem joint_witness_nonvacuous :
    let v := witnessSchemeSeq witnessAj witnessEta witnessM witnessForcing witnessPhi0 witnessPhi1 1
    witnessA.domain < (LinearPMap.posDefSqrt witnessA).domain ∧
    (LinearPMap.posDefSqrt witnessA).domain < ⊤ ∧
    ∃ hs : IsEllipticSplitting witnessA 3 witnessAj ![1, 2],
      IsSchemeWeights witnessEta ∧
      IsOpLipschitz witnessM 1 ∧
      witnessM ((2 : ℝ) • witnessPhi0) ≠ (2 : ℝ) • witnessM witnessPhi0 ∧
      IsClassicalHyperbolicSolution witnessA witnessM witnessForcing witnessPhi0 witnessPhi1 1
        witnessSol ∧
      (∀ n : ℕ, 1 ≤ n →
        IsParallelScheme witnessAj witnessEta witnessM witnessForcing witnessPhi0 witnessPhi1 1 n
          (v n)) ∧
      (∃ C₁ > 0, ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, k ≤ n →
        ‖witnessSol (gridPt 1 n k) - v n k‖ ≤ C₁ * tau 1 n ^ (1 : ℝ)) ∧
      (∃ C₂ > 0, ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, k < n →
        ‖solDeriv 1 witnessSol (gridPt 1 n k) - (tau 1 n)⁻¹ • (v n (k + 1) - v n k)‖ ≤
          C₂ * tau 1 n ^ (1 : ℝ)) ∧
      (∀ n : ℕ, 2 ≤ n → ∀ k : ℕ, 1 ≤ k → k < n →
        ‖gridError 1 n witnessSol (v n) (k + 1)‖ ≤
          Real.exp (schemeExpConst hs.hm_pos ![1, 2] 1 * gridPt 1 n (k - 1)) *
            (schemeGamma0 hs.hm_pos ![1, 2] 1 1 n *
                ‖(tau 1 n)⁻¹ • (gridError 1 n witnessSol (v n) 1 -
                  gridError 1 n witnessSol (v n) 0)‖ +
              schemeGamma1 hs.hm_pos ![1, 2] 1 1 n * ‖gridError 1 n witnessSol (v n) 0‖ +
              schemeTheta hs witnessEta witnessM witnessForcing witnessSol 1 n k)) ∧
      (∀ n : ℕ, 2 ≤ n → ∀ k : ℕ, 1 ≤ k → k < n →
        ‖(tau 1 n)⁻¹ • (gridError 1 n witnessSol (v n) (k + 1) -
            gridError 1 n witnessSol (v n) k)‖ ≤
          ‖(tau 1 n)⁻¹ • (gridError 1 n witnessSol (v n) 1 -
              gridError 1 n witnessSol (v n) 0)‖ +
            (Real.sqrt (tau 1 n * gridPt 1 n k))⁻¹ * ‖gridError 1 n witnessSol (v n) 0‖ +
            schemeThetaTilde hs witnessEta witnessM 1 witnessForcing witnessPhi0 witnessSol
              (v n) 1 n k) ∧
      (∃ u_lin : ℝ → witnessH,
        IsClassicalHyperbolicSolution witnessA 0 witnessLinearForcing witnessPhi0 witnessPhi1 1
          u_lin ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, solDeriv 1 u_lin t ∈ (LinearPMap.posDefSqrt witnessA).domain) ∧
        ContinuousOn (fun t ↦ sqrtApplyOrZero witnessA (solDeriv 1 u_lin t)) (Set.Icc 0 1) ∧
        Set.EqOn witnessSol u_lin (Set.Icc 0 1)) := by
  intro v
  have hsep := witnessA_strict_domain_separation
  have hs := witness_isEllipticSplitting
  have hη := witnessEta_isSchemeWeights
  have hM := witnessM_isOpLipschitz
  have hu := witnessSol_isClassicalHyperbolicSolution
  have hscheme : ∀ n : ℕ, 1 ≤ n →
      IsParallelScheme witnessAj witnessEta witnessM witnessForcing witnessPhi0 witnessPhi1 1 n
        (v n) :=
    witnessSchemeSeq_isParallelScheme witnessAj witnessEta witnessM witnessForcing
      witnessPhi0 witnessPhi1 1
  obtain ⟨C₁, hC₁, hres22⟩ := result_two_two hs hη hM zero_lt_one hu zero_lt_one le_rfl
    witnessForcing_lipschitz witnessSol_applySqrtA_lipschitz
  obtain ⟨C₂, hC₂, hres2⟩ := result_two hs hη hM zero_lt_one hu zero_lt_one le_rfl
    witnessForcing_lipschitz witnessSol_secondDeriv_lipschitz
  have hφ₁_dom : witnessPhi1 ∈ (LinearPMap.posDefSqrt witnessA).domain := by
    rw [witnessPhi1_def]
    exact (LinearPMap.posDefSqrt witnessA).domain.zero_mem
  have hf_lin_c1 : ∃ f' : ℝ → witnessH, ContinuousOn f' (Set.Icc 0 1) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt witnessLinearForcing (f' t) (Set.Icc 0 1) t := by
    refine ⟨fun t ↦ (6 * t) • witnessPhi0,
      ((continuous_const.mul continuous_id).smul continuous_const).continuousOn, fun t _ ↦ ?_⟩
    have hd : HasDerivAt (fun s : ℝ ↦ 2 + 3 * (s ^ 2 + 1)) (6 * t) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 + 1) (2 * t) t := by
        simpa using (hasDerivAt_pow 2 t).add_const (1 : ℝ)
      have h2 := (h1.const_mul (3 : ℝ)).const_add (2 : ℝ)
      rwa [show (3 : ℝ) * (2 * t) = 6 * t by ring] at h2
    exact (hd.smul_const witnessPhi0).hasDerivWithinAt
  obtain ⟨u_lin, hu_lin, hu_lin_dom, hu_lin_cont, hu_lin_uniq⟩ :=
    remark_two_one hs.isSelfAdjoint_A hs.hasLowerBound_A hs.alpha_pos zero_lt_one
      witnessPhi0_mem_domain hφ₁_dom (Or.inl hf_lin_c1)
  refine ⟨hsep.1, hsep.2, hs, hη, hM, witnessM_nonlinear, hu, hscheme,
    ⟨C₁, hC₁, fun n hn k hk ↦ hres22 hn (hscheme n hn) k hk⟩,
    ⟨C₂, hC₂, fun n hn k hk ↦ hres2 hn (hscheme n hn) k hk⟩,
    fun n hn k hk1 hkn ↦
      theorem_three_one hs hη hM zero_lt_one hu
        (isParallelScheme_iff.mp (hscheme n (by omega))).2 hk1 hkn,
    fun n hn k hk1 hkn ↦
      theorem_six_one hs hη hM zero_lt_one hu
        (isParallelScheme_iff.mp (hscheme n (by omega))).2 hk1 hkn,
    ⟨u_lin, hu_lin, hu_lin_dom, hu_lin_cont,
      hu_lin_uniq witnessSol witnessSol_isClassicalLinearSolution⟩⟩

end Papers.arxiv_2202_12381
