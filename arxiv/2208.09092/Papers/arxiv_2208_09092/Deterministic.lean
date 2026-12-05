module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Elena Braverman and Alexandra Rodkina, "On Target-Oriented Control of Hénon and Lozi maps",
arXiv:2208.09092 (v1), https://arxiv.org/abs/2208.09092 (DOI: 10.1080/10236198.2022.2088286).
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Deterministic Target-Oriented Control (VMTOC) Stabilization

Formalization of Section 2.1 ("General deterministic step-dependent control") of Elena Braverman
and Alexandra Rodkina, *On Target-Oriented Control of Hénon and Lozi maps*
(`arXiv:2208.09092v1`), covering step-dependent matrix/diagonal Vector Modified Target-Oriented
Control (VMTOC) on arbitrary finite-dimensional real normed spaces, local asymptotic stability in a
ball, diagonal stabilization in arbitrary norms and in the `ℓ_∞` norm, mean-value linearization
bounds, and a concrete nonlinear two-dimensional Hénon map non-vacuity witness.

## Main declarations

- `Papers.arxiv_2208_09092.vmtocStep`, `Papers.arxiv_2208_09092.vmtocOrbit`: single step and
  orbit of step-dependent VMTOC dynamics with respect to a finite basis
  `b : Module.Basis (Fin m) ℝ E`.
- `Papers.arxiv_2208_09092.IsAsymptoticallyStableInBall`,
  `Papers.arxiv_2208_09092.isAsymptoticallyStableInBall_iff`: Lyapunov stability and attractivity
  on `Metric.ball xStar R`.
- `Papers.arxiv_2208_09092.vmtocOrbit_mem_ball_and_norm_le`,
  `Papers.arxiv_2208_09092.vmtocOrbit_tendsto`,
  `Papers.arxiv_2208_09092.isAsymptoticallyStableInBall_vmtoc`: contraction-based invariance,
  exponential convergence rate, and asymptotic stability in `Metric.ball xStar R`.
- `Papers.arxiv_2208_09092.exists_diagonal_vmtoc_asymptoticallyStable`,
  `Papers.arxiv_2208_09092.exists_threshold_variable_diagonal_vmtoc_asymptoticallyStable`:
  constant and step-dependent diagonal VMTOC stabilization for locally Lipschitz maps in arbitrary
  finite-dimensional norms.
- `Papers.arxiv_2208_09092.exists_diagonal_linfty_vmtoc_asymptoticallyStable`: componentwise
  matrix-Lipschitz diagonal stabilization in the `ℓ_∞` norm and `Matrix.Norms.Operator` norm bound.
- `Papers.arxiv_2208_09092.componentwise_lipschitz_of_fderiv_bound`: componentwise Lipschitz bound
  from partial Fréchet-derivative bounds on a ball.
- `Papers.arxiv_2208_09092.henon_threeHalves_oneHalf_vmtoc_witness`: concrete nonlinear 2D Hénon
  map witness instantiating the `ℓ_∞` and Euclidean stabilization theorems.

## Source correspondence

- `GDEA-2021-0365-R2-final_formatted_corrected_for_arxiv.tex`
  (`arXiv:2208.09092v1`, Section 2.1):
  - Equations (2)–(3): `vmtocStep`, `vmtocOrbit`,
    `vmtocStep_sub_eq`, `IsAsymptoticallyStableInBall`.
  - Theorem 2.1: `vmtocOrbit_mem_ball_and_norm_le`,
    `vmtocOrbit_tendsto`, `isAsymptoticallyStableInBall_vmtoc`.
  - Corollary 2.2: `exists_diagonal_vmtoc_asymptoticallyStable`,
    `exists_threshold_variable_diagonal_vmtoc_asymptoticallyStable`.
  - Corollary 2.3:
    `exists_diagonal_linfty_vmtoc_asymptoticallyStable`.
  - Remark 2.1: `componentwise_lipschitz_of_fderiv_bound`.

Note on generality: `vmtocOrbit_mem_ball_and_norm_le`, `vmtocOrbit_tendsto`,
`isAsymptoticallyStableInBall_vmtoc`, and the corollaries omit redundant `0 < R` and `0 < L`
positivity hypotheses (strictly generalizing to all `R, L : ℝ`, as `Metric.ball xStar R` is empty
when `R ≤ 0` and `max 1 L ≥ 1` for all `L`), and Theorem 2.1 holds for arbitrary matrix sequences
`U` without requiring diagonality. In Corollary 2.3, zero row sums `L_i = ∑ j, A i j = 0` are
guarded by setting `d i = 0`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_09092

open scoped Matrix

/-! ### Step-Dependent VMTOC Dynamics and Stability Predicate -/

section Dynamics

variable {m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- One step of Vector Modified Target-Oriented Control (VMTOC) with target `T`, control matrix
`U`, and map `F`, relative to a finite basis `b : Module.Basis (Fin m) ℝ E`. -/
noncomputable def vmtocStep (b : Module.Basis (Fin m) ℝ E) (F : E → E) (T : E)
    (U : Matrix (Fin m) (Fin m) ℝ) (x : E) : E :=
  Matrix.toLin b b U T + Matrix.toLin b b (1 - U) (F x)

/-- Definitional expansion of `vmtocStep`. -/
theorem vmtocStep_def (b : Module.Basis (Fin m) ℝ E) (F : E → E) (T : E)
    (U : Matrix (Fin m) (Fin m) ℝ) (x : E) :
    vmtocStep b F T U x = Matrix.toLin b b U T + Matrix.toLin b b (1 - U) (F x) := by
  rfl

/-- Orbit of the step-dependent VMTOC system starting at `x₀` with step matrices `U (n + 1)`. -/
noncomputable def vmtocOrbit (b : Module.Basis (Fin m) ℝ E) (F : E → E) (T : E)
    (U : ℕ → Matrix (Fin m) (Fin m) ℝ) (x₀ : E) : ℕ → E
  | 0 => x₀
  | n + 1 => vmtocStep b F T (U (n + 1)) (vmtocOrbit b F T U x₀ n)

/-- Definitional recursion characterization of `vmtocOrbit`. -/
theorem vmtocOrbit_def (b : Module.Basis (Fin m) ℝ E) (F : E → E) (T : E)
    (U : ℕ → Matrix (Fin m) (Fin m) ℝ) (x₀ : E) :
    vmtocOrbit b F T U x₀ =
      Nat.rec x₀ (fun n prev => vmtocStep b F T (U (n + 1)) prev) := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih =>
    change vmtocStep b F T (U (n + 1)) (vmtocOrbit b F T U x₀ n) =
      vmtocStep b F T (U (n + 1))
        (Nat.rec x₀ (fun k prev => vmtocStep b F T (U (k + 1)) prev) n)
    rw [ih]

@[simp, grind =]
theorem vmtocOrbit_zero (b : Module.Basis (Fin m) ℝ E) (F : E → E) (T : E)
    (U : ℕ → Matrix (Fin m) (Fin m) ℝ) (x₀ : E) :
    vmtocOrbit b F T U x₀ 0 = x₀ := by
  rfl

@[simp, grind =]
theorem vmtocOrbit_succ (b : Module.Basis (Fin m) ℝ E) (F : E → E) (T : E)
    (U : ℕ → Matrix (Fin m) (Fin m) ℝ) (x₀ : E) (n : ℕ) :
    vmtocOrbit b F T U x₀ (n + 1) =
      vmtocStep b F T (U (n + 1)) (vmtocOrbit b F T U x₀ n) := by
  rfl

@[simp]
theorem vmtocStep_sub_eq (b : Module.Basis (Fin m) ℝ E) (F : E → E) (xStar : E)
    (U : Matrix (Fin m) (Fin m) ℝ) (x : E) :
    vmtocStep b F xStar U x - xStar = Matrix.toLin b b (1 - U) (F x - xStar) := by
  simp only [vmtocStep_def, map_sub, Matrix.toLin_one, LinearMap.sub_apply, LinearMap.id_apply]
  abel

end Dynamics

section Stability

variable {E : Type*} [NormedAddCommGroup E]

/-- Asymptotic stability of `xStar` in `Metric.ball xStar R` for a discrete orbit family
`orbit : E → ℕ → E`: Lyapunov stability at `xStar` together with attractivity on
`Metric.ball xStar R`. -/
def IsAsymptoticallyStableInBall (orbit : E → ℕ → E) (xStar : E) (R : ℝ) : Prop :=
  (∀ ε > 0, ∃ δ > 0, ∀ x₀ ∈ Metric.ball xStar R,
      ‖x₀ - xStar‖ < δ → ∀ n, ‖orbit x₀ n - xStar‖ < ε) ∧
    ∀ x₀ ∈ Metric.ball xStar R, Filter.Tendsto (orbit x₀) Filter.atTop (nhds xStar)

/-- Definitional equality for `IsAsymptoticallyStableInBall`. -/
theorem isAsymptoticallyStableInBall_def (orbit : E → ℕ → E) (xStar : E) (R : ℝ) :
    IsAsymptoticallyStableInBall orbit xStar R =
      ((∀ ε > 0, ∃ δ > 0, ∀ x₀ ∈ Metric.ball xStar R,
          ‖x₀ - xStar‖ < δ → ∀ n, ‖orbit x₀ n - xStar‖ < ε) ∧
        ∀ x₀ ∈ Metric.ball xStar R, Filter.Tendsto (orbit x₀) Filter.atTop (nhds xStar)) := by
  rfl

@[simp, grind =]
theorem isAsymptoticallyStableInBall_iff (orbit : E → ℕ → E) (xStar : E) (R : ℝ) :
    IsAsymptoticallyStableInBall orbit xStar R ↔
      (∀ ε > 0, ∃ δ > 0, ∀ x₀ ∈ Metric.ball xStar R,
          ‖x₀ - xStar‖ < δ → ∀ n, ‖orbit x₀ n - xStar‖ < ε) ∧
        ∀ x₀ ∈ Metric.ball xStar R, Filter.Tendsto (orbit x₀) Filter.atTop (nhds xStar) := by
  rfl

end Stability

/-! ### Contraction Stability for General Step-Dependent VMTOC -/

section GeneralContraction

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Under a uniform contraction bound `‖(I - U_n)(F x - xStar)‖ ≤ νStar * ‖x - xStar‖` on
`Metric.ball xStar R` with `νStar ∈ (0, 1)`, every VMTOC orbit starting in `Metric.ball xStar R`
remains in `Metric.ball xStar R` and decays geometrically with rate `νStar ^ n`. -/
theorem vmtocOrbit_mem_ball_and_norm_le {b : Module.Basis (Fin m) ℝ E} {F : E → E} {xStar : E}
    {U : ℕ → Matrix (Fin m) (Fin m) ℝ} {R νStar : ℝ} (hν : νStar ∈ Set.Ioo (0 : ℝ) 1)
    (hcontr : ∀ n ≥ 1, ∀ x ∈ Metric.ball xStar R,
      ‖Matrix.toLin b b (1 - U n) (F x - xStar)‖ ≤ νStar * ‖x - xStar‖)
    {x₀ : E} (hx₀ : x₀ ∈ Metric.ball xStar R) (n : ℕ) :
    vmtocOrbit b F xStar U x₀ n ∈ Metric.ball xStar R ∧
      ‖vmtocOrbit b F xStar U x₀ n - xStar‖ ≤ νStar ^ n * ‖x₀ - xStar‖ := by
  induction n with
  | zero => simp [hx₀]
  | succ n ih =>
    obtain ⟨hmem_n, hnorm_n⟩ := ih
    have hstep :
        ‖vmtocOrbit b F xStar U x₀ (n + 1) - xStar‖ ≤ νStar ^ (n + 1) * ‖x₀ - xStar‖ := by
      rw [vmtocOrbit_succ, vmtocStep_sub_eq]
      calc
        ‖Matrix.toLin b b (1 - U (n + 1)) (F (vmtocOrbit b F xStar U x₀ n) - xStar)‖
            ≤ νStar * ‖vmtocOrbit b F xStar U x₀ n - xStar‖ :=
          hcontr (n + 1) (Nat.succ_pos n) _ hmem_n
        _ ≤ νStar * (νStar ^ n * ‖x₀ - xStar‖) :=
          mul_le_mul_of_nonneg_left hnorm_n hν.1.le
        _ = νStar ^ (n + 1) * ‖x₀ - xStar‖ := by
          rw [pow_succ', mul_assoc]
    refine ⟨?_, hstep⟩
    rw [Metric.mem_ball, dist_eq_norm] at hx₀ ⊢
    have hpow_le : νStar ^ (n + 1) ≤ 1 := pow_le_one₀ hν.1.le hν.2.le
    calc
      ‖vmtocOrbit b F xStar U x₀ (n + 1) - xStar‖
          ≤ νStar ^ (n + 1) * ‖x₀ - xStar‖ := hstep
      _ ≤ 1 * ‖x₀ - xStar‖ := mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _)
      _ < R := by simpa only [one_mul] using hx₀

/-- Every VMTOC orbit starting in `Metric.ball xStar R` converges to `xStar` under the uniform
contraction hypothesis. -/
theorem vmtocOrbit_tendsto {b : Module.Basis (Fin m) ℝ E} {F : E → E} {xStar : E}
    {U : ℕ → Matrix (Fin m) (Fin m) ℝ} {R νStar : ℝ} (hν : νStar ∈ Set.Ioo (0 : ℝ) 1)
    (hcontr : ∀ n ≥ 1, ∀ x ∈ Metric.ball xStar R,
      ‖Matrix.toLin b b (1 - U n) (F x - xStar)‖ ≤ νStar * ‖x - xStar‖)
    {x₀ : E} (hx₀ : x₀ ∈ Metric.ball xStar R) :
    Filter.Tendsto (vmtocOrbit b F xStar U x₀) Filter.atTop (nhds xStar) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Filter.Tendsto (fun n : ℕ => νStar ^ n * ‖x₀ - xStar‖) Filter.atTop (nhds 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hν.1.le hν.2).mul_const ‖x₀ - xStar‖
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun n => (vmtocOrbit_mem_ball_and_norm_le hν hcontr hx₀ n).2) hlim

/-- Under a uniform contraction bound on `Metric.ball xStar R` with `νStar ∈ (0, 1)`, `xStar` is
asymptotically stable in `Metric.ball xStar R` for the step-dependent VMTOC dynamics. -/
theorem isAsymptoticallyStableInBall_vmtoc {b : Module.Basis (Fin m) ℝ E} {F : E → E} {xStar : E}
    {U : ℕ → Matrix (Fin m) (Fin m) ℝ} {R νStar : ℝ} (hν : νStar ∈ Set.Ioo (0 : ℝ) 1)
    (hcontr : ∀ n ≥ 1, ∀ x ∈ Metric.ball xStar R,
      ‖Matrix.toLin b b (1 - U n) (F x - xStar)‖ ≤ νStar * ‖x - xStar‖) :
    IsAsymptoticallyStableInBall (vmtocOrbit b F xStar U) xStar R := by
  refine ⟨fun ε hε => ⟨ε, hε, fun x₀ hx₀ hx₀_lt n => ?_⟩,
    fun x₀ hx₀ => vmtocOrbit_tendsto hν hcontr hx₀⟩
  have hpow_le : νStar ^ n ≤ 1 := pow_le_one₀ hν.1.le hν.2.le
  calc
    ‖vmtocOrbit b F xStar U x₀ n - xStar‖ ≤ νStar ^ n * ‖x₀ - xStar‖ :=
      (vmtocOrbit_mem_ball_and_norm_le hν hcontr hx₀ n).2
    _ ≤ 1 * ‖x₀ - xStar‖ := mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _)
    _ < ε := by simpa only [one_mul] using hx₀_lt

end GeneralContraction

/-! ### Diagonal VMTOC Stabilization in Arbitrary Finite-Dimensional Norms -/

section DiagonalArbitraryNorm

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma one_sub_diagonal_eq (d : Fin m → ℝ) :
    (1 : Matrix (Fin m) (Fin m) ℝ) - Matrix.diagonal d = Matrix.diagonal fun i => 1 - d i := by
  rw [← Matrix.diagonal_one, Matrix.diagonal_sub]

private lemma scalar_diagonal_const (c : ℝ) :
    (1 : Matrix (Fin m) (Fin m) ℝ) - Matrix.diagonal (fun _ : Fin m => 1 - c) =
      Matrix.scalar (Fin m) c := by
  rw [one_sub_diagonal_eq, Matrix.scalar_apply]
  congr 1
  ext i
  ring

/-- Constant scalar-diagonal VMTOC stabilization in an arbitrary finite-dimensional real normed
space `E`: if `‖F x - xStar‖ ≤ L * ‖x - xStar‖` on `Metric.ball xStar R` and `νStar ∈ (0, 1)`,
then `d i = 1 - νStar / max 1 L` lies in `[0, 1)`, yields contraction factor `νStar`, and makes
`xStar` asymptotically stable in `Metric.ball xStar R`. -/
theorem exists_diagonal_vmtoc_asymptoticallyStable (b : Module.Basis (Fin m) ℝ E)
    {F : E → E} {xStar : E} {R L νStar : ℝ}
    (hLip : ∀ x ∈ Metric.ball xStar R, ‖F x - xStar‖ ≤ L * ‖x - xStar‖)
    (hν : νStar ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ d : Fin m → ℝ, (∀ i, d i ∈ Set.Ico (0 : ℝ) 1) ∧
      (∀ x ∈ Metric.ball xStar R,
        ‖Matrix.toLin b b (1 - Matrix.diagonal d) (F x - xStar)‖ ≤ νStar * ‖x - xStar‖) ∧
      IsAsymptoticallyStableInBall
        (vmtocOrbit b F xStar (fun _ => Matrix.diagonal d)) xStar R := by
  let M : ℝ := max 1 L
  have hM_ge : 1 ≤ M := le_max_left 1 L
  have hM_pos : 0 < M := zero_lt_one.trans_le hM_ge
  let c : ℝ := νStar / M
  have hc_pos : 0 < c := div_pos hν.1 hM_pos
  have hc_le : c ≤ 1 := (div_le_one hM_pos).mpr (hν.2.le.trans hM_ge)
  let d : Fin m → ℝ := fun _ => 1 - c
  have hd_mem : ∀ i, d i ∈ Set.Ico (0 : ℝ) 1 :=
    fun _ => ⟨sub_nonneg.mpr hc_le, sub_lt_self 1 hc_pos⟩
  have hcontr : ∀ x ∈ Metric.ball xStar R,
      ‖Matrix.toLin b b (1 - Matrix.diagonal d) (F x - xStar)‖ ≤ νStar * ‖x - xStar‖ := by
    intro x hx
    rw [scalar_diagonal_const c, Matrix.toLin_scalar, LinearMap.smul_apply, LinearMap.id_apply,
      norm_smul, Real.norm_of_nonneg hc_pos.le]
    calc
      c * ‖F x - xStar‖ ≤ c * (L * ‖x - xStar‖) := mul_le_mul_of_nonneg_left (hLip x hx) hc_pos.le
      _ = νStar * (L / M) * ‖x - xStar‖ := by dsimp only [c]; ring
      _ ≤ νStar * 1 * ‖x - xStar‖ := by
        have hLM : L / M ≤ 1 := (div_le_one hM_pos).mpr (le_max_right 1 L)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hLM hν.1.le) (norm_nonneg _)
      _ = νStar * ‖x - xStar‖ := by ring
  refine ⟨d, hd_mem, hcontr, ?_⟩
  exact isAsymptoticallyStableInBall_vmtoc hν fun _ _ x hx => hcontr x hx

private lemma norm_toLin_one_sub_diagonal_le (b : Module.Basis (Fin m) ℝ E)
    {d : Fin m → ℝ} {dStar : ℝ} (hd : ∀ i, dStar ≤ d i ∧ d i < 1) (v : E) :
    ‖Matrix.toLin b b (1 - Matrix.diagonal d) v‖ ≤
      (1 - dStar) * (∑ i : Fin m, ‖(b.equivFunL : E →L[ℝ] Fin m → ℝ)‖ * ‖b i‖) * ‖v‖ := by
  rw [one_sub_diagonal_eq, Matrix.toLin_apply]
  have hterm : ∀ i : Fin m,
      ‖((Matrix.diagonal fun k => 1 - d k) *ᵥ b.repr v) i • b i‖ ≤
        (1 - dStar) * (‖(b.equivFunL : E →L[ℝ] Fin m → ℝ)‖ * ‖b i‖ * ‖v‖) := by
    intro i
    rw [Matrix.mulVec_diagonal, ← b.equivFun_apply, norm_smul, Real.norm_eq_abs, abs_mul]
    have h1d_nonneg : 0 ≤ 1 - d i := sub_nonneg.mpr (hd i).2.le
    have h1d_le : |1 - d i| ≤ 1 - dStar := by
      rw [abs_of_nonneg h1d_nonneg]
      linarith [(hd i).1]
    have hcoord : |b.equivFun v i| ≤ ‖(b.equivFunL : E →L[ℝ] Fin m → ℝ)‖ * ‖v‖ := by
      have h1 : |b.equivFun v i| ≤ ‖b.equivFunL v‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (b.equivFunL v) i
      exact h1.trans (ContinuousLinearMap.le_opNorm (b.equivFunL : E →L[ℝ] Fin m → ℝ) v)
    have hmul : |1 - d i| * |b.equivFun v i| ≤
        (1 - dStar) * (‖(b.equivFunL : E →L[ℝ] Fin m → ℝ)‖ * ‖v‖) :=
      mul_le_mul h1d_le hcoord (abs_nonneg _) (le_trans (abs_nonneg _) h1d_le)
    calc
      |1 - d i| * |b.equivFun v i| * ‖b i‖
          ≤ (1 - dStar) * (‖(b.equivFunL : E →L[ℝ] Fin m → ℝ)‖ * ‖v‖) * ‖b i‖ :=
        mul_le_mul_of_nonneg_right hmul (norm_nonneg _)
      _ = (1 - dStar) * (‖(b.equivFunL : E →L[ℝ] Fin m → ℝ)‖ * ‖b i‖ * ‖v‖) := by ring
  calc
    ‖∑ i : Fin m, ((Matrix.diagonal fun k => 1 - d k) *ᵥ b.repr v) i • b i‖
        ≤ ∑ i : Fin m, ‖((Matrix.diagonal fun k => 1 - d k) *ᵥ b.repr v) i • b i‖ :=
      norm_sum_le _ _
    _ ≤ ∑ i : Fin m, (1 - dStar) * (‖(b.equivFunL : E →L[ℝ] Fin m → ℝ)‖ * ‖b i‖ * ‖v‖) :=
      Finset.sum_le_sum fun i _ => hterm i
    _ = (1 - dStar) * (∑ i : Fin m, ‖(b.equivFunL : E →L[ℝ] Fin m → ℝ)‖ * ‖b i‖) * ‖v‖ := by
      simp only [← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]

/-- Step-dependent threshold diagonal VMTOC stabilization in an arbitrary finite-dimensional real
normed space `E`: there exists a uniform threshold `dStar ∈ [0, 1)` such that any step-dependent
diagonal controls `dn n i ∈ [dStar, 1)` satisfy the `νStar`-contraction condition and make `xStar`
asymptotically stable in `Metric.ball xStar R`. -/
theorem exists_threshold_variable_diagonal_vmtoc_asymptoticallyStable
    (b : Module.Basis (Fin m) ℝ E) {F : E → E} {xStar : E} {R L νStar : ℝ}
    (hLip : ∀ x ∈ Metric.ball xStar R, ‖F x - xStar‖ ≤ L * ‖x - xStar‖)
    (hν : νStar ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ dStar ∈ Set.Ico (0 : ℝ) 1,
      ∀ dn : ℕ → Fin m → ℝ, (∀ n i, dStar ≤ dn n i ∧ dn n i < 1) →
        (∀ n ≥ 1, ∀ x ∈ Metric.ball xStar R,
          ‖Matrix.toLin b b (1 - Matrix.diagonal (dn n)) (F x - xStar)‖ ≤ νStar * ‖x - xStar‖) ∧
        IsAsymptoticallyStableInBall
          (vmtocOrbit b F xStar (fun n => Matrix.diagonal (dn n))) xStar R := by
  let C : ℝ := ∑ i : Fin m, ‖(b.equivFunL : E →L[ℝ] Fin m → ℝ)‖ * ‖b i‖
  have hC_nonneg : 0 ≤ C := Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  let M : ℝ := max 1 (C * L)
  have hM_ge : 1 ≤ M := le_max_left 1 (C * L)
  have hM_pos : 0 < M := zero_lt_one.trans_le hM_ge
  let gap : ℝ := νStar / M
  have hgap_pos : 0 < gap := div_pos hν.1 hM_pos
  have hgap_le : gap ≤ 1 := (div_le_one hM_pos).mpr (hν.2.le.trans hM_ge)
  let dStar : ℝ := 1 - gap
  refine ⟨dStar, ⟨sub_nonneg.mpr hgap_le, sub_lt_self 1 hgap_pos⟩, fun dn hdn => ?_⟩
  have hcontr : ∀ n ≥ 1, ∀ x ∈ Metric.ball xStar R,
      ‖Matrix.toLin b b (1 - Matrix.diagonal (dn n)) (F x - xStar)‖ ≤ νStar * ‖x - xStar‖ := by
    intro n _ x hx
    have hlin := norm_toLin_one_sub_diagonal_le b (hdn n) (F x - xStar)
    have h1dStar_eq : 1 - dStar = gap := by dsimp only [dStar]; ring
    have h1dStar_nonneg : 0 ≤ 1 - dStar := h1dStar_eq ▸ hgap_pos.le
    calc
      ‖Matrix.toLin b b (1 - Matrix.diagonal (dn n)) (F x - xStar)‖
          ≤ (1 - dStar) * C * ‖F x - xStar‖ := hlin
      _ ≤ (1 - dStar) * C * (L * ‖x - xStar‖) :=
        mul_le_mul_of_nonneg_left (hLip x hx) (mul_nonneg h1dStar_nonneg hC_nonneg)
      _ = νStar * (C * L / M) * ‖x - xStar‖ := by
        rw [h1dStar_eq]; dsimp only [gap]; ring
      _ ≤ νStar * 1 * ‖x - xStar‖ := by
        have hCLM : C * L / M ≤ 1 := (div_le_one hM_pos).mpr (le_max_right 1 (C * L))
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hCLM hν.1.le) (norm_nonneg _)
      _ = νStar * ‖x - xStar‖ := by ring
  exact ⟨hcontr, isAsymptoticallyStableInBall_vmtoc hν hcontr⟩

end DiagonalArbitraryNorm

/-! ### Componentwise `ℓ_∞` Diagonal Stabilization and Mean-Value Linearization -/

section LinftyAndLinearization

private lemma linfty_row_bound_aux {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (hA : ∀ i j, 0 ≤ A i j) {νStar : ℝ} (hν : νStar ∈ Set.Ioo (0 : ℝ) 1) :
    let L : Fin m → ℝ := fun i => ∑ j, A i j
    let d : Fin m → ℝ := fun i => if L i = 0 then 0 else max (1 - νStar / L i) 0
    (∀ i, d i ∈ Set.Ico (0 : ℝ) 1) ∧ ∀ i, (1 - d i) * L i ≤ νStar := by
  intro L d
  have hL_nonneg : ∀ i, 0 ≤ L i := fun i => Finset.sum_nonneg fun j _ => hA i j
  refine ⟨fun i => ?_, fun i => ?_⟩
  · dsimp only [d]
    split_ifs with hLi0
    · exact ⟨le_rfl, zero_lt_one⟩
    · have hLi_pos : 0 < L i := lt_of_le_of_ne (hL_nonneg i) (Ne.symm hLi0)
      have hdiv_pos : 0 < νStar / L i := div_pos hν.1 hLi_pos
      exact ⟨le_max_right _ _, max_lt (sub_lt_self 1 hdiv_pos) zero_lt_one⟩
  · dsimp only [d]
    split_ifs with hLi0
    · simp [hLi0, hν.1.le]
    · have hLi_pos : 0 < L i := lt_of_le_of_ne (hL_nonneg i) (Ne.symm hLi0)
      have h1_sub : 1 - max (1 - νStar / L i) 0 ≤ νStar / L i := by
        linarith [le_max_left (1 - νStar / L i) 0]
      calc
        (1 - max (1 - νStar / L i) 0) * L i ≤ (νStar / L i) * L i :=
          mul_le_mul_of_nonneg_right h1_sub hLi_pos.le
        _ = νStar := div_mul_cancel₀ νStar hLi0

/-- Componentwise diagonal VMTOC stabilization on `Fin m → ℝ` (`ℓ_∞` norm): given an entrywise
nonnegative matrix `A` satisfying `|F x i - xStar i| ≤ ∑ j, A i j * |x j - xStar j|` on
`Metric.ball xStar R` and `νStar ∈ (0, 1)`, there exists a diagonal control vector
`d : Fin m → [0, 1)` with `ℓ_∞` operator norm `‖(1 - diagonal d) * A‖ ≤ νStar` such that for
every step-dependent diagonal sequence `dn n i ∈ [d i, 1)`, `xStar` is asymptotically stable in
`Metric.ball xStar R`. -/
theorem exists_diagonal_linfty_vmtoc_asymptoticallyStable {m : ℕ} {F : (Fin m → ℝ) → (Fin m → ℝ)}
    {xStar : Fin m → ℝ} {R : ℝ} {A : Matrix (Fin m) (Fin m) ℝ} {νStar : ℝ}
    (hA : ∀ i j, 0 ≤ A i j)
    (hLip : ∀ x ∈ Metric.ball xStar R, ∀ i, |F x i - xStar i| ≤ ∑ j, A i j * |x j - xStar j|)
    (hν : νStar ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ d : Fin m → ℝ, (∀ i, d i ∈ Set.Ico (0 : ℝ) 1) ∧
      (open scoped Matrix.Norms.Operator in ‖(1 - Matrix.diagonal d) * A‖ ≤ νStar) ∧
      ∀ dn : ℕ → Fin m → ℝ, (∀ n i, d i ≤ dn n i ∧ dn n i < 1) →
        IsAsymptoticallyStableInBall
          (vmtocOrbit (Pi.basisFun ℝ (Fin m)) F xStar (fun n => Matrix.diagonal (dn n)))
          xStar R := by
  let L : Fin m → ℝ := fun i => ∑ j, A i j
  let d : Fin m → ℝ := fun i => if L i = 0 then 0 else max (1 - νStar / L i) 0
  obtain ⟨hd_mem, hrow_le⟩ := linfty_row_bound_aux A hA hν
  have hop_norm : open scoped Matrix.Norms.Operator in ‖(1 - Matrix.diagonal d) * A‖ ≤ νStar := by
    open scoped Matrix.Norms.Operator in
    rw [Matrix.linfty_opNorm_def]
    have hle : (Finset.univ.sup fun i : Fin m =>
        ∑ j : Fin m, ‖((1 - Matrix.diagonal d) * A) i j‖₊) ≤ ⟨νStar, hν.1.le⟩ :=
      Finset.sup_le fun i _ => by
        change ((∑ j : Fin m, ‖((1 - Matrix.diagonal d) * A) i j‖₊ : NNReal) : ℝ) ≤ νStar
        rw [NNReal.coe_sum]
        calc
          ∑ j : Fin m, (‖((1 - Matrix.diagonal d) * A) i j‖₊ : ℝ)
              = ∑ j : Fin m, (1 - d i) * A i j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [coe_nnNorm, one_sub_diagonal_eq, Matrix.diagonal_mul, Real.norm_eq_abs,
              abs_of_nonneg (mul_nonneg (sub_nonneg.mpr (hd_mem i).2.le) (hA i j))]
          _ = (1 - d i) * L i := by rw [← Finset.mul_sum]
          _ ≤ νStar := hrow_le i
    exact_mod_cast hle
  refine ⟨d, hd_mem, hop_norm, fun dn hdn => ?_⟩
  refine isAsymptoticallyStableInBall_vmtoc hν fun n _ x hx => ?_
  rw [Matrix.toLin_eq_toLin', Matrix.toLin'_apply, one_sub_diagonal_eq]
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hν.1.le (norm_nonneg _))).mpr fun i => ?_
  rw [Matrix.mulVec_diagonal, Pi.sub_apply, Real.norm_eq_abs, abs_mul]
  have h1dn_pos : 0 < 1 - dn n i := sub_pos.mpr (hdn n i).2
  have h1dn_le : 1 - dn n i ≤ 1 - d i := sub_le_sub_left (hdn n i).1 1
  have hsum_nonneg : 0 ≤ ∑ j, A i j * |x j - xStar j| :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hA i j) (abs_nonneg _)
  have hcoord_le : ∀ j, |x j - xStar j| ≤ ‖x - xStar‖ := fun j => by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - xStar) j
  calc
    |1 - dn n i| * |F x i - xStar i|
        = (1 - dn n i) * |F x i - xStar i| := by rw [abs_of_pos h1dn_pos]
    _ ≤ (1 - dn n i) * ∑ j, A i j * |x j - xStar j| :=
      mul_le_mul_of_nonneg_left (hLip x hx i) h1dn_pos.le
    _ ≤ (1 - d i) * ∑ j, A i j * |x j - xStar j| :=
      mul_le_mul_of_nonneg_right h1dn_le hsum_nonneg
    _ ≤ (1 - d i) * ∑ j, A i j * ‖x - xStar‖ := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_)
        (sub_nonneg.mpr (hd_mem i).2.le)
      exact mul_le_mul_of_nonneg_left (hcoord_le j) (hA i j)
    _ = (1 - d i) * L i * ‖x - xStar‖ := by rw [← Finset.sum_mul, mul_assoc]
    _ ≤ νStar * ‖x - xStar‖ := mul_le_mul_of_nonneg_right (hrow_le i) (norm_nonneg _)

/-- Componentwise Lipschitz bound from partial Fréchet-derivative bounds on an open ball:
if `F : (Fin m → ℝ) → (Fin m → ℝ)` is differentiable on `Metric.ball xStar R` and
`|fderiv ℝ (fun z => F z i) y (Pi.single j 1)| ≤ A i j` for all `y ∈ Metric.ball xStar R`, then
`|F x i - F xStar i| ≤ ∑ j, A i j * |x j - xStar j|` for all `x ∈ Metric.ball xStar R`. -/
theorem componentwise_lipschitz_of_fderiv_bound {m : ℕ} {F : (Fin m → ℝ) → (Fin m → ℝ)}
    {xStar : Fin m → ℝ} {R : ℝ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hF : DifferentiableOn ℝ F (Metric.ball xStar R))
    (hderiv : ∀ y ∈ Metric.ball xStar R, ∀ i j,
      |fderiv ℝ (fun z => F z i) y (Pi.single j 1)| ≤ A i j) :
    ∀ x ∈ Metric.ball xStar R, ∀ i,
      |F x i - F xStar i| ≤ ∑ j, A i j * |x j - xStar j| := by
  intro x hx i
  have hxStar : xStar ∈ Metric.ball xStar R :=
    Metric.mem_ball_self (dist_nonneg.trans_lt (Metric.mem_ball.mp hx))
  let γ : ℝ → Fin m → ℝ := AffineMap.lineMap xStar x
  have hseg : Set.MapsTo γ (Set.Icc 0 1) (Metric.ball xStar R) :=
    (convex_ball xStar R).mapsTo_lineMap hxStar hx
  let Fi : (Fin m → ℝ) → ℝ := fun z => F z i
  let g : ℝ → ℝ := Fi ∘ γ
  let g' : ℝ → ℝ := fun t => fderiv ℝ Fi (γ t) (x - xStar)
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt g (g' t) (Set.Icc 0 1) t := by
    intro t ht
    have hγt : γ t ∈ Metric.ball xStar R := hseg ht
    have hF_at : DifferentiableAt ℝ F (γ t) :=
      (hF (γ t) hγt).differentiableAt (Metric.isOpen_ball.mem_nhds hγt)
    have hFi_at : HasFDerivAt Fi (fderiv ℝ Fi (γ t)) (γ t) :=
      ((differentiableAt_pi.mp hF_at) i).hasFDerivAt
    exact (HasFDerivAt.comp_hasDerivAt t hFi_at AffineMap.hasDerivAt_lineMap).hasDerivWithinAt
  have hdecomp : x - xStar = ∑ j : Fin m, (x j - xStar j) • Pi.single j (1 : ℝ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖g' t‖ ≤ ∑ j, A i j * |x j - xStar j| := by
    intro t ht
    have hγt : γ t ∈ Metric.ball xStar R := hseg (Set.Ico_subset_Icc_self ht)
    have hlin : g' t = ∑ j : Fin m, (x j - xStar j) * fderiv ℝ Fi (γ t) (Pi.single j 1) := by
      dsimp only [g']
      conv_lhs => rw [hdecomp]
      simp [map_sum, map_smul, smul_eq_mul]
    rw [Real.norm_eq_abs, hlin]
    calc
      |∑ j : Fin m, (x j - xStar j) * fderiv ℝ Fi (γ t) (Pi.single j 1)|
          ≤ ∑ j : Fin m, |(x j - xStar j) * fderiv ℝ Fi (γ t) (Pi.single j 1)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin m, |x j - xStar j| * |fderiv ℝ Fi (γ t) (Pi.single j 1)| := by
        refine Finset.sum_congr rfl fun j _ => abs_mul _ _
      _ ≤ ∑ j : Fin m, |x j - xStar j| * A i j :=
        Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (hderiv (γ t) hγt i j) (abs_nonneg _)
      _ = ∑ j : Fin m, A i j * |x j - xStar j| := by
        refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment_01' hg_deriv hbound
  simpa [g, Fi, γ, Real.norm_eq_abs] using hmvt

end LinftyAndLinearization

/-! ### Non-Vacuity Witness on a Nonlinear 2D Hénon Map -/

section NonVacuityWitness

private noncomputable def henonTwoD (p : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![p 1 + 1 - (3 / 2 : ℝ) * (p 0) ^ 2, (1 / 2 : ℝ) * p 0]

private lemma henonTwoD_fixed :
    henonTwoD ![(2 / 3 : ℝ), 1 / 3] = ![(2 / 3 : ℝ), 1 / 3] := by
  ext i
  fin_cases i <;> norm_num [henonTwoD]

private lemma hasFDerivAt_henonTwoD_zero (y : Fin 2 → ℝ) :
    HasFDerivAt (fun z : Fin 2 → ℝ => henonTwoD z 0)
      ((-3 * y 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0 +
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1) y := by
  have h0 : HasFDerivAt (fun z : Fin 2 → ℝ => z 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0) y :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).hasFDerivAt
  have h1 : HasFDerivAt (fun z : Fin 2 → ℝ => z 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1) y :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).hasFDerivAt
  have hsq : HasFDerivAt (fun z : Fin 2 → ℝ => (z 0) ^ 2)
      ((2 * y 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0) y := by
    have hmul : HasFDerivAt (fun z : Fin 2 → ℝ => z 0 * z 0)
        (y 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0 +
          y 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0) y :=
      h0.mul h0
    convert hmul using 1
    · ext z; simp [pow_two]
    · ext v; simp [two_mul, add_smul]
  have hfull := (h1.add_const 1).sub (hsq.const_mul (3 / 2 : ℝ))
  have hfun : (fun z : Fin 2 → ℝ => henonTwoD z 0) =
      (fun x : Fin 2 → ℝ => x 1 + 1) - (fun z : Fin 2 → ℝ => (3 / 2 : ℝ) * (z 0) ^ 2) := by
    ext z; simp [henonTwoD]
  rw [hfun]
  convert hfull using 1
  ext v
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  ring

private lemma hasFDerivAt_henonTwoD_one (y : Fin 2 → ℝ) :
    HasFDerivAt (fun z : Fin 2 → ℝ => henonTwoD z 1)
      ((1 / 2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0) y := by
  have h0 : HasFDerivAt (fun z : Fin 2 → ℝ => z 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0) y :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).hasFDerivAt
  have hfull := h0.const_mul (1 / 2 : ℝ)
  have hfun : (fun z : Fin 2 → ℝ => (1 / 2 : ℝ) * z 0) =
      fun z : Fin 2 → ℝ => henonTwoD z 1 := by
    ext z
    simp [henonTwoD]
  rwa [hfun] at hfull

/-- Non-vacuity witness instantiating `componentwise_lipschitz_of_fderiv_bound`,
`exists_diagonal_linfty_vmtoc_asymptoticallyStable`,
`exists_diagonal_vmtoc_asymptoticallyStable`, and
`exists_threshold_variable_diagonal_vmtoc_asymptoticallyStable` on the nonlinear 2D Hénon map
`F(x, y) = (y + 1 - (3/2) x^2, (1/2) x)` around its unstable equilibrium `(2/3, 1/3)` on
`Metric.ball xStar (1 / 3)` in both `ℓ_∞` (`Fin 2 → ℝ`) and `ℓ_2` (`EuclideanSpace ℝ (Fin 2)`). -/
theorem henon_threeHalves_oneHalf_vmtoc_witness :
    let F : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun p => ![p 1 + 1 - (3 / 2 : ℝ) * (p 0) ^ 2,
      (1 / 2 : ℝ) * p 0]
    let xStar : Fin 2 → ℝ := ![(2 / 3 : ℝ), 1 / 3]
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(3 : ℝ), 1], ![1 / 2, 0]]
    let F₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x => WithLp.toLp 2 (F (WithLp.ofLp x))
    let xStar₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 xStar
    (∃ d : Fin 2 → ℝ, (∀ i, d i ∈ Set.Ico (0 : ℝ) 1) ∧
      (open scoped Matrix.Norms.Operator in ‖(1 - Matrix.diagonal d) * A‖ ≤ (4 / 5 : ℝ)) ∧
      ∀ dn : ℕ → Fin 2 → ℝ, (∀ n i, d i ≤ dn n i ∧ dn n i < 1) →
        IsAsymptoticallyStableInBall
          (vmtocOrbit (Pi.basisFun ℝ (Fin 2)) F xStar (fun n => Matrix.diagonal (dn n)))
          xStar (1 / 3)) ∧
    (∃ d : Fin 2 → ℝ, (∀ i, d i ∈ Set.Ico (0 : ℝ) 1) ∧
      IsAsymptoticallyStableInBall
        (vmtocOrbit (Pi.basisFun ℝ (Fin 2)) F xStar (fun _ => Matrix.diagonal d))
        xStar (1 / 3)) ∧
    (∃ dStar ∈ Set.Ico (0 : ℝ) 1,
      ∀ dn : ℕ → Fin 2 → ℝ, (∀ n i, dStar ≤ dn n i ∧ dn n i < 1) →
        IsAsymptoticallyStableInBall
          (vmtocOrbit (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis F₂ xStar₂
            (fun n => Matrix.diagonal (dn n)))
          xStar₂ (1 / 3)) := by
  dsimp only
  change
    (∃ d : Fin 2 → ℝ, (∀ i, d i ∈ Set.Ico (0 : ℝ) 1) ∧
      (open scoped Matrix.Norms.Operator in
        ‖(1 - Matrix.diagonal d) * Matrix.of ![![(3 : ℝ), 1], ![1 / 2, 0]]‖ ≤ (4 / 5 : ℝ)) ∧
      ∀ dn : ℕ → Fin 2 → ℝ, (∀ n i, d i ≤ dn n i ∧ dn n i < 1) →
        IsAsymptoticallyStableInBall
          (vmtocOrbit (Pi.basisFun ℝ (Fin 2)) henonTwoD ![(2 / 3 : ℝ), 1 / 3]
            (fun n => Matrix.diagonal (dn n)))
          ![(2 / 3 : ℝ), 1 / 3] (1 / 3)) ∧
    (∃ d : Fin 2 → ℝ, (∀ i, d i ∈ Set.Ico (0 : ℝ) 1) ∧
      IsAsymptoticallyStableInBall
        (vmtocOrbit (Pi.basisFun ℝ (Fin 2)) henonTwoD ![(2 / 3 : ℝ), 1 / 3]
          (fun _ => Matrix.diagonal d))
        ![(2 / 3 : ℝ), 1 / 3] (1 / 3)) ∧
    (∃ dStar ∈ Set.Ico (0 : ℝ) 1,
      ∀ dn : ℕ → Fin 2 → ℝ, (∀ n i, dStar ≤ dn n i ∧ dn n i < 1) →
        IsAsymptoticallyStableInBall
          (vmtocOrbit (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
            (fun x => WithLp.toLp 2 (henonTwoD (WithLp.ofLp x)))
            (WithLp.toLp 2 ![(2 / 3 : ℝ), 1 / 3])
            (fun n => Matrix.diagonal (dn n)))
          (WithLp.toLp 2 ![(2 / 3 : ℝ), 1 / 3]) (1 / 3))
  let xStar : Fin 2 → ℝ := ![(2 / 3 : ℝ), 1 / 3]
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(3 : ℝ), 1], ![1 / 2, 0]]
  have hdiff : DifferentiableOn ℝ henonTwoD (Metric.ball xStar (1 / 3)) := by
    intro y _
    refine (differentiableAt_pi.mpr fun i => ?_).differentiableWithinAt
    fin_cases i
    · exact (hasFDerivAt_henonTwoD_zero y).differentiableAt
    · exact (hasFDerivAt_henonTwoD_one y).differentiableAt
  have hderiv : ∀ y ∈ Metric.ball xStar (1 / 3), ∀ i j : Fin 2,
      |fderiv ℝ (fun z => henonTwoD z i) y (Pi.single j 1)| ≤ A i j := by
    intro y hy i j
    have hy0_abs : |y 0 - 2 / 3| < 1 / 3 := by
      have hy0 := (norm_le_pi_norm (y - xStar) 0).trans_lt (Metric.mem_ball.mp hy)
      simpa [xStar, Real.norm_eq_abs] using hy0
    have hy0_bd : |y 0| ≤ 1 := abs_le.mpr ⟨by linarith [(abs_lt.mp hy0_abs).1],
      by linarith [(abs_lt.mp hy0_abs).2]⟩
    fin_cases i
    · change |(fderiv ℝ (fun z => henonTwoD z 0) y) (Pi.single j 1)| ≤ A 0 j
      rw [(hasFDerivAt_henonTwoD_zero y).fderiv]
      fin_cases j
      · simpa [add_apply, smul_apply, A, abs_mul] using
          mul_le_mul_of_nonneg_left hy0_bd (by norm_num : (0 : ℝ) ≤ 3)
      · simp [add_apply, smul_apply, A]
    · change |(fderiv ℝ (fun z => henonTwoD z 1) y) (Pi.single j 1)| ≤ A 1 j
      rw [(hasFDerivAt_henonTwoD_one y).fderiv]
      fin_cases j <;> simp [smul_apply, A]
  have hLip_comp : ∀ x ∈ Metric.ball xStar (1 / 3), ∀ i,
      |henonTwoD x i - xStar i| ≤ ∑ j, A i j * |x j - xStar j| := by
    intro x hx i
    have h0 := componentwise_lipschitz_of_fderiv_bound hdiff hderiv x hx i
    rwa [show henonTwoD xStar = xStar from henonTwoD_fixed] at h0
  have hA : ∀ i j : Fin 2, 0 ≤ A i j := fun i j => by
    fin_cases i <;> fin_cases j <;> norm_num [A]
  have hν : (4 / 5 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have hcor23 := exists_diagonal_linfty_vmtoc_asymptoticallyStable hA hLip_comp hν
  have hLip_norm : ∀ x ∈ Metric.ball xStar (1 / 3), ‖henonTwoD x - xStar‖ ≤ 4 * ‖x - xStar‖ := by
    intro x hx
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    have hcoord : ∀ j : Fin 2, |x j - xStar j| ≤ ‖x - xStar‖ := fun j => by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - xStar) j
    have h1 := (hLip_comp x hx i).trans
      (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hcoord j) (hA i j))
    rw [← Finset.sum_mul] at h1
    have hrow_le : ∑ j : Fin 2, A i j ≤ 4 := by
      fin_cases i <;> norm_num [A, Fin.sum_univ_two]
    calc
      ‖(henonTwoD x - xStar) i‖ = |henonTwoD x i - xStar i| := Real.norm_eq_abs _
      _ ≤ (∑ j : Fin 2, A i j) * ‖x - xStar‖ := h1
      _ ≤ 4 * ‖x - xStar‖ := mul_le_mul_of_nonneg_right hrow_le (norm_nonneg _)
  obtain ⟨d, hd, _, hstab⟩ :=
    exists_diagonal_vmtoc_asymptoticallyStable (Pi.basisFun ℝ (Fin 2)) hLip_norm hν
  have hLip_l2 : ∀ x ∈ Metric.ball (WithLp.toLp 2 xStar) (1 / 3),
      ‖WithLp.toLp 2 (henonTwoD (WithLp.ofLp x)) - WithLp.toLp 2 xStar‖ ≤
        8 * ‖x - WithLp.toLp 2 xStar‖ := by
    intro x hx
    have hpi_le : ‖WithLp.ofLp x - xStar‖ ≤ ‖x - WithLp.toLp 2 xStar‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j =>
        PiLp.norm_apply_le (x - WithLp.toLp 2 xStar) j
    have hx_mem : WithLp.ofLp x ∈ Metric.ball xStar (1 / 3) := by
      rw [Metric.mem_ball, dist_eq_norm] at hx ⊢
      exact hpi_le.trans_lt hx
    have hL2_le_two : ∀ v : Fin 2 → ℝ, ‖WithLp.toLp 2 v‖ ≤ 2 * ‖v‖ := fun v => by
      rw [PiLp.norm_eq_of_L2, Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have hterm : ∀ i : Fin 2, ‖v i‖ ^ 2 ≤ ‖v‖ ^ 2 := fun i =>
        pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) 2
      calc
        ∑ i : Fin 2, ‖v i‖ ^ 2 ≤ ∑ _i : Fin 2, ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ => hterm i
        _ = 2 * ‖v‖ ^ 2 := by simp
        _ ≤ (2 * ‖v‖) ^ 2 := by nlinarith [sq_nonneg ‖v‖]
    calc
      ‖WithLp.toLp 2 (henonTwoD (WithLp.ofLp x)) - WithLp.toLp 2 xStar‖
          = ‖WithLp.toLp 2 (henonTwoD (WithLp.ofLp x) - xStar)‖ := rfl
      _ ≤ 2 * ‖henonTwoD (WithLp.ofLp x) - xStar‖ := hL2_le_two _
      _ ≤ 2 * (4 * ‖WithLp.ofLp x - xStar‖) := mul_le_mul_of_nonneg_left (hLip_norm _ hx_mem)
          (by norm_num)
      _ ≤ 8 * ‖x - WithLp.toLp 2 xStar‖ := by linarith
  obtain ⟨dStar, hdStar, hvar⟩ :=
    exists_threshold_variable_diagonal_vmtoc_asymptoticallyStable
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis hLip_l2 hν
  exact ⟨hcor23, ⟨d, hd, hstab⟩, ⟨dStar, hdStar, fun dn hdn => (hvar dn hdn).2⟩⟩

end NonVacuityWitness

end Papers.arxiv_2208_09092
