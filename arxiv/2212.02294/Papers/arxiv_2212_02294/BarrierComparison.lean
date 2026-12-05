module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Permenter, "Log-domain interior-point
   methods for convex quadratic programming", arXiv:2212.02294,
   https://arxiv.org/abs/2212.02294. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2212_02294.NewtonStep

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Comparison of Log-Domain Newton Updates with Primal and Dual Barrier Methods

Comparison between the log-domain interior-point Newton update $v \leftarrow v + d(v, \mu)$ and
classical primal and dual logarithmic barrier Newton steps, together with positivity bounds for
damped barrier updates, joint non-vacuity witnesses for `IsRegularQP` and primal/dual barrier
steps, and counterexamples illustrating why the unclamped feasible-$\mu$ set
$\{\mu > 0 : \|d(v, \mu)\|_\infty \le 1\}$ can have infimum zero or be empty.

## Main declarations

- `Papers.arxiv_2212_02294.IsPrimalBarrierOpt`, `Papers.arxiv_2212_02294.IsPrimalBarrierStep`,
  `Papers.arxiv_2212_02294.primalBarrierStep_eq_newtonDir`,
  `Papers.arxiv_2212_02294.dampedPrimalBarrier_eq_log_update`: primal barrier optimality and
  Newton step equations, equivalence with the first-order primal
  linearization $s \circ (\mathbf{1} - d(v, \mu))$, and damped
  log-domain equivalence.
- `Papers.arxiv_2212_02294.IsDualBarrierOpt`, `Papers.arxiv_2212_02294.IsDualBarrierStep`,
  `Papers.arxiv_2212_02294.dualBarrierStep_eq_newtonDir`,
  `Papers.arxiv_2212_02294.dampedDualBarrier_eq_log_update`: dual barrier optimality and Newton
  step equations, equivalence with the first-order dual
  linearization $\lambda \circ (\mathbf{1} + d(v, \mu))$, and damped
  log-domain equivalence.
- `Papers.arxiv_2212_02294.barrierStep_pos_of_norm_le_sub`,
  `Papers.arxiv_2212_02294.barrierStep_log_arg_pos_of_norm_le_sub`: componentwise lower bounds
  for $\mathbf{1} \pm \alpha^{-1} d$ and strict positivity of the logarithm arguments when
  $\|d\|_\infty \le 1 - \varepsilon$ and $\alpha \ge 1$.
- `Papers.arxiv_2212_02294.exists_regularQP_witness_fin2_fin3`,
  `Papers.arxiv_2212_02294.exists_primalDualBarrierStep_witness`: concrete non-degenerate
  witnesses on `Fin 2` variables and `Fin 3` constraints satisfying `IsRegularQP` and the joint
  primal/dual barrier step hypotheses with a nonzero Newton direction.
- `Papers.arxiv_2212_02294.errata_unclamped_longstep_sInf_zero`,
  `Papers.arxiv_2212_02294.exists_empty_longStep_feasibleMu_set`: concrete regular QPs where
  the unclamped feasible-$\mu$ set $\{\mu > 0 : \|d(v, \mu)\|_\infty \le 1\}$ has `sInf` equal to
  $0$ or is empty.

## Source correspondence

Corresponds to Section 4 of Frank Permenter, *Log-domain interior-point
methods for convex quadratic programming*, `arXiv:2212.02294` (submitted 2022-12-05):
- , , :
  Section 4.1 (`IsPrimalBarrierStep`, `primalBarrierStep_eq_newtonDir`).
- , : Section 4.2 (`IsDualBarrierStep`,
  `dualBarrierStep_eq_newtonDir`).
- Section 4.3: `barrierStep_pos_of_norm_le_sub`, `barrierStep_log_arg_pos_of_norm_le_sub`,
  `exists_primalDualBarrierStep_witness`.
- Section 3.2 / Section 4.3:
  `errata_unclamped_longstep_sInf_zero`, `exists_empty_longStep_feasibleMu_set`.
-/

@[expose] public section

namespace Papers.arxiv_2212_02294

open Matrix Set
open scoped BigOperators ComplexOrder

section PrimalBarrier

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Primal logarithmic barrier optimality conditions:
`Aᵀ *ᵥ lam = W *ᵥ x + c`, `s = A *ᵥ x + b`, and `μ • s⁻¹ = lam`. -/
def IsPrimalBarrierOpt (W : Matrix ι ι ℝ) (c : ι → ℝ) (A : Matrix κ ι ℝ) (b : κ → ℝ)
    (μ : ℝ) (x : ι → ℝ) (s lam : κ → ℝ) : Prop :=
  Aᵀ *ᵥ lam = W *ᵥ x + c ∧
  s = A *ᵥ x + b ∧
  μ • (fun i ↦ (s i)⁻¹) = lam

/-- Definitional unfolding of `IsPrimalBarrierOpt`. -/
theorem isPrimalBarrierOpt_def (W : Matrix ι ι ℝ) (c : ι → ℝ) (A : Matrix κ ι ℝ) (b : κ → ℝ)
    (μ : ℝ) (x : ι → ℝ) (s lam : κ → ℝ) :
    IsPrimalBarrierOpt W c A b μ x s lam =
      (Aᵀ *ᵥ lam = W *ᵥ x + c ∧ s = A *ᵥ x + b ∧ μ • (fun i ↦ (s i)⁻¹) = lam) := rfl

@[simp, grind =] theorem isPrimalBarrierOpt_iff {W : Matrix ι ι ℝ} {c : ι → ℝ}
    {A : Matrix κ ι ℝ} {b : κ → ℝ} {μ : ℝ} {x : ι → ℝ} {s lam : κ → ℝ} :
    IsPrimalBarrierOpt W c A b μ x s lam ↔
      Aᵀ *ᵥ lam = W *ᵥ x + c ∧ s = A *ᵥ x + b ∧ μ • (fun i ↦ (s i)⁻¹) = lam := Iff.rfl

/-- For `μ > 0` and strictly positive slack `s`, the primal barrier optimality conditions are
equivalent to `IsCentralPathPoint W c A b μ x s lam`. -/
theorem isPrimalBarrierOpt_iff_isCentralPathPoint {W : Matrix ι ι ℝ} {c : ι → ℝ}
    {A : Matrix κ ι ℝ} {b : κ → ℝ} {μ : ℝ} (hμ : 0 < μ) {x : ι → ℝ} {s lam : κ → ℝ}
    (hs_pos : ∀ i, 0 < s i) :
    IsPrimalBarrierOpt W c A b μ x s lam ↔ IsCentralPathPoint W c A b μ x s lam := by
  rw [isPrimalBarrierOpt_iff, isCentralPathPoint_iff]
  constructor
  · rintro ⟨hdual, hs_eq, hcomp⟩
    refine ⟨hdual, hs_eq, fun i ↦ ?_, fun i ↦ (hs_pos i).le, fun i ↦ ?_⟩
    · have hi := congr_fun hcomp i
      simp only [Pi.smul_apply, smul_eq_mul] at hi
      rw [← hi]
      exact mul_nonneg hμ.le (inv_nonneg.mpr (hs_pos i).le)
    · have hi := congr_fun hcomp i
      simp only [Pi.smul_apply, smul_eq_mul] at hi
      rw [← hi, ← mul_assoc, mul_comm (s i) μ, mul_assoc,
        mul_inv_cancel₀ (hs_pos i).ne', mul_one]
  · rintro ⟨hdual, hs_eq, _, _, hcomp⟩
    refine ⟨hdual, hs_eq, ?_⟩
    ext i
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← hcomp i, mul_comm (s i), mul_assoc, mul_inv_cancel₀ (hs_pos i).ne', mul_one]

/-- Primal barrier Newton iteration equations:
`Aᵀ *ᵥ (lam + dlam) = W *ᵥ (x + dx) + c`, `s + ds = A *ᵥ (x + dx) + b`, and
`μ • (fun i ↦ (s i)⁻¹ - (s i)⁻¹ ^ 2 * ds i) = lam + dlam`. -/
def IsPrimalBarrierStep (W : Matrix ι ι ℝ) (c : ι → ℝ) (A : Matrix κ ι ℝ) (b : κ → ℝ)
    (μ : ℝ) (x : ι → ℝ) (s lam : κ → ℝ) (dx : ι → ℝ) (ds dlam : κ → ℝ) : Prop :=
  Aᵀ *ᵥ (lam + dlam) = W *ᵥ (x + dx) + c ∧
  s + ds = A *ᵥ (x + dx) + b ∧
  μ • (fun i ↦ (s i)⁻¹ - (s i)⁻¹ ^ 2 * ds i) = lam + dlam

/-- Definitional unfolding of `IsPrimalBarrierStep`. -/
theorem isPrimalBarrierStep_def (W : Matrix ι ι ℝ) (c : ι → ℝ) (A : Matrix κ ι ℝ) (b : κ → ℝ)
    (μ : ℝ) (x : ι → ℝ) (s lam : κ → ℝ) (dx : ι → ℝ) (ds dlam : κ → ℝ) :
    IsPrimalBarrierStep W c A b μ x s lam dx ds dlam =
      (Aᵀ *ᵥ (lam + dlam) = W *ᵥ (x + dx) + c ∧
        s + ds = A *ᵥ (x + dx) + b ∧
        μ • (fun i ↦ (s i)⁻¹ - (s i)⁻¹ ^ 2 * ds i) = lam + dlam) := rfl

@[simp, grind =] theorem isPrimalBarrierStep_iff {W : Matrix ι ι ℝ} {c : ι → ℝ}
    {A : Matrix κ ι ℝ} {b : κ → ℝ} {μ : ℝ} {x : ι → ℝ} {s lam : κ → ℝ}
    {dx : ι → ℝ} {ds dlam : κ → ℝ} :
    IsPrimalBarrierStep W c A b μ x s lam dx ds dlam ↔
      Aᵀ *ᵥ (lam + dlam) = W *ᵥ (x + dx) + c ∧
        s + ds = A *ᵥ (x + dx) + b ∧
        μ • (fun i ↦ (s i)⁻¹ - (s i)⁻¹ ^ 2 * ds i) = lam + dlam := Iff.rfl

/-- Equivalence of a primal barrier Newton step with the
first-order primal linearization `s * (1 - newtonDir W c A b v μ)` of the log-domain update. -/
theorem primalBarrierStep_eq_newtonDir [DecidableEq ι] [DecidableEq κ]
    {W : Matrix ι ι ℝ} {c : ι → ℝ} {A : Matrix κ ι ℝ} {b : κ → ℝ}
    (hreg : IsRegularQP W c A b) {μ : ℝ} (hμ : 0 < μ)
    {x : ι → ℝ} {s lam : κ → ℝ} {dx : ι → ℝ} {ds dlam : κ → ℝ} {v : κ → ℝ}
    (hs_pos : ∀ i, 0 < s i) (hs_v : s = Real.sqrt μ • vecExp (-v))
    (hstep : IsPrimalBarrierStep W c A b μ x s lam dx ds dlam) :
    s + ds = s * (1 - newtonDir W c A b v μ) ∧ ds = -(s * newtonDir W c A b v μ) := by
  obtain ⟨hdual, hfeas, hcomp⟩ := hstep
  have hsq_pos : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
  have hsq_ne : Real.sqrt μ ≠ 0 := hsq_pos.ne'
  let xHat : ι → ℝ := x + dx
  let dHat : κ → ℝ := fun i ↦ -(s i)⁻¹ * ds i
  have hnd1 : Real.sqrt μ • (Aᵀ *ᵥ (vecExp v + vecExp v * dHat)) = W *ᵥ xHat + c := by
    rw [← Matrix.mulVec_smul, ← hdual]
    congr 1
    rw [← hcomp]
    ext i
    have hsi : s i = Real.sqrt μ * Real.exp (-v i) := by
      simpa [Pi.smul_apply, vecExp_apply, smul_eq_mul] using congr_fun hs_v i
    simp only [Pi.smul_apply, Pi.add_apply, Pi.mul_apply, vecExp_apply, smul_eq_mul, dHat]
    rw [hsi, Real.exp_neg]
    have hexp_ne : Real.exp (v i) ≠ 0 := (Real.exp_pos (v i)).ne'
    field_simp [hsq_ne, hexp_ne]
    rw [Real.sq_sqrt hμ.le]
    ring
  have hnd2 : Real.sqrt μ • (vecExp (-v) - vecExp (-v) * dHat) = A *ᵥ xHat + b := by
    rw [← hfeas]
    ext i
    have hsi : s i = Real.sqrt μ * Real.exp (-v i) := by
      simpa [Pi.smul_apply, vecExp_apply, smul_eq_mul] using congr_fun hs_v i
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.mul_apply, Pi.add_apply, Pi.neg_apply,
      vecExp_apply, smul_eq_mul, dHat]
    calc
      Real.sqrt μ * (Real.exp (-v i) - Real.exp (-v i) * (-(s i)⁻¹ * ds i)) =
          Real.sqrt μ * Real.exp (-v i) + (Real.sqrt μ * Real.exp (-v i)) * (s i)⁻¹ * ds i := by
        ring
      _ = s i + s i * (s i)⁻¹ * ds i := by rw [← hsi]
      _ = s i + ds i := by rw [mul_inv_cancel₀ (hs_pos i).ne', one_mul]
  have hd_eq : dHat = newtonDir W c A b v μ :=
    ((isNewtonDirection_iff_eq hreg v hμ dHat xHat).mp ⟨hnd1, hnd2⟩).1
  have hds_eq : ds = -(s * newtonDir W c A b v μ) := by
    ext i
    have hi : -(s i)⁻¹ * ds i = newtonDir W c A b v μ i := congr_fun hd_eq i
    simp only [Pi.neg_apply, Pi.mul_apply]
    calc
      ds i = s i * ((s i)⁻¹ * ds i) := by
        rw [← mul_assoc, mul_inv_cancel₀ (hs_pos i).ne', one_mul]
      _ = -(s i * (-(s i)⁻¹ * ds i)) := by ring
      _ = -(s i * newtonDir W c A b v μ i) := by rw [hi]
  refine ⟨?_, hds_eq⟩
  rw [hds_eq]
  ext i
  simp only [Pi.add_apply, Pi.neg_apply, Pi.mul_apply, Pi.sub_apply, Pi.one_apply]
  ring

/-- Equivalence between the damped primal barrier update `s + α⁻¹ • ds` and the log-domain
substitution `v ↦ -log(exp(-v) * (1 - α⁻¹ • d))`. -/
theorem dampedPrimalBarrier_eq_log_update {κ : Type*} {μ α : ℝ} {s ds v d : κ → ℝ}
    (hs_v : s = Real.sqrt μ • vecExp (-v)) (hds : ds = -(s * d))
    (hpos : ∀ i, 0 < (vecExp (-v) * (1 - α⁻¹ • d)) i) :
    s + α⁻¹ • ds = s * (1 - α⁻¹ • d) ∧
      Real.sqrt μ • vecExp (-(fun i ↦ -Real.log ((vecExp (-v) * (1 - α⁻¹ • d)) i))) =
        s + α⁻¹ • ds := by
  have hstep_eq : s + α⁻¹ • ds = s * (1 - α⁻¹ • d) := by
    rw [hds]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.mul_apply, Pi.sub_apply,
      Pi.one_apply, smul_eq_mul]
    ring
  refine ⟨hstep_eq, ?_⟩
  rw [hstep_eq, hs_v]
  ext i
  have hposi : 0 < Real.exp (-v i) * (1 - α⁻¹ • d) i := by
    simpa [Pi.mul_apply, Pi.neg_apply, vecExp_apply] using hpos i
  simp only [Pi.smul_apply, Pi.mul_apply, Pi.neg_apply, vecExp_apply, smul_eq_mul, neg_neg]
  rw [Real.exp_log hposi, ← mul_assoc]

end PrimalBarrier

section DualBarrier

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Dual logarithmic barrier optimality conditions:
`W *ᵥ u = W *ᵥ gamma`, `Aᵀ *ᵥ lam = W *ᵥ u + c`, and `A *ᵥ gamma + b = μ • lam⁻¹`. -/
def IsDualBarrierOpt (W : Matrix ι ι ℝ) (c : ι → ℝ) (A : Matrix κ ι ℝ) (b : κ → ℝ)
    (μ : ℝ) (gamma u : ι → ℝ) (lam : κ → ℝ) : Prop :=
  W *ᵥ u = W *ᵥ gamma ∧
  Aᵀ *ᵥ lam = W *ᵥ u + c ∧
  A *ᵥ gamma + b = μ • (fun i ↦ (lam i)⁻¹)

/-- Definitional unfolding of `IsDualBarrierOpt`. -/
theorem isDualBarrierOpt_def (W : Matrix ι ι ℝ) (c : ι → ℝ) (A : Matrix κ ι ℝ) (b : κ → ℝ)
    (μ : ℝ) (gamma u : ι → ℝ) (lam : κ → ℝ) :
    IsDualBarrierOpt W c A b μ gamma u lam =
      (W *ᵥ u = W *ᵥ gamma ∧ Aᵀ *ᵥ lam = W *ᵥ u + c ∧
        A *ᵥ gamma + b = μ • (fun i ↦ (lam i)⁻¹)) := rfl

@[simp, grind =] theorem isDualBarrierOpt_iff {W : Matrix ι ι ℝ} {c : ι → ℝ}
    {A : Matrix κ ι ℝ} {b : κ → ℝ} {μ : ℝ} {gamma u : ι → ℝ} {lam : κ → ℝ} :
    IsDualBarrierOpt W c A b μ gamma u lam ↔
      W *ᵥ u = W *ᵥ gamma ∧ Aᵀ *ᵥ lam = W *ᵥ u + c ∧
        A *ᵥ gamma + b = μ • (fun i ↦ (lam i)⁻¹) := Iff.rfl

/-- For `μ > 0` and strictly positive `lam`, `IsDualBarrierOpt` yields a central-path point
`(gamma, A *ᵥ gamma + b, lam)`. -/
theorem isDualBarrierOpt_imp_isCentralPathPoint {W : Matrix ι ι ℝ} {c : ι → ℝ}
    {A : Matrix κ ι ℝ} {b : κ → ℝ} {μ : ℝ} (hμ : 0 < μ) {gamma u : ι → ℝ} {lam : κ → ℝ}
    (hlam_pos : ∀ i, 0 < lam i) (hopt : IsDualBarrierOpt W c A b μ gamma u lam) :
    IsCentralPathPoint W c A b μ gamma (A *ᵥ gamma + b) lam := by
  obtain ⟨hW, hdual, hcomp⟩ := hopt
  rw [isCentralPathPoint_iff]
  refine ⟨by rw [hdual, hW], rfl, fun i ↦ (hlam_pos i).le, fun i ↦ ?_, fun i ↦ ?_⟩
  · have hi := congr_fun hcomp i
    simp only [Pi.smul_apply, smul_eq_mul] at hi
    rw [hi]
    exact mul_nonneg hμ.le (inv_nonneg.mpr (hlam_pos i).le)
  · have hi := congr_fun hcomp i
    simp only [Pi.smul_apply, smul_eq_mul] at hi
    rw [hi, mul_assoc, inv_mul_cancel₀ (hlam_pos i).ne', mul_one]

/-- Dual barrier Newton iteration equations:
`W *ᵥ (u + du) = W *ᵥ (gamma + dgamma)`, `Aᵀ *ᵥ (lam + dlam) = W *ᵥ (u + du) + c`, and
`A *ᵥ (gamma + dgamma) + b = μ • (fun i ↦ (lam i)⁻¹ - (lam i)⁻¹ ^ 2 * dlam i)`. -/
def IsDualBarrierStep (W : Matrix ι ι ℝ) (c : ι → ℝ) (A : Matrix κ ι ℝ) (b : κ → ℝ)
    (μ : ℝ) (gamma u : ι → ℝ) (lam : κ → ℝ) (dgamma du : ι → ℝ) (dlam : κ → ℝ) : Prop :=
  W *ᵥ (u + du) = W *ᵥ (gamma + dgamma) ∧
  Aᵀ *ᵥ (lam + dlam) = W *ᵥ (u + du) + c ∧
  A *ᵥ (gamma + dgamma) + b = μ • (fun i ↦ (lam i)⁻¹ - (lam i)⁻¹ ^ 2 * dlam i)

/-- Definitional unfolding of `IsDualBarrierStep`. -/
theorem isDualBarrierStep_def (W : Matrix ι ι ℝ) (c : ι → ℝ) (A : Matrix κ ι ℝ) (b : κ → ℝ)
    (μ : ℝ) (gamma u : ι → ℝ) (lam : κ → ℝ) (dgamma du : ι → ℝ) (dlam : κ → ℝ) :
    IsDualBarrierStep W c A b μ gamma u lam dgamma du dlam =
      (W *ᵥ (u + du) = W *ᵥ (gamma + dgamma) ∧
        Aᵀ *ᵥ (lam + dlam) = W *ᵥ (u + du) + c ∧
        A *ᵥ (gamma + dgamma) + b = μ • (fun i ↦ (lam i)⁻¹ - (lam i)⁻¹ ^ 2 * dlam i)) := rfl

@[simp, grind =] theorem isDualBarrierStep_iff {W : Matrix ι ι ℝ} {c : ι → ℝ}
    {A : Matrix κ ι ℝ} {b : κ → ℝ} {μ : ℝ} {gamma u : ι → ℝ} {lam : κ → ℝ}
    {dgamma du : ι → ℝ} {dlam : κ → ℝ} :
    IsDualBarrierStep W c A b μ gamma u lam dgamma du dlam ↔
      W *ᵥ (u + du) = W *ᵥ (gamma + dgamma) ∧
        Aᵀ *ᵥ (lam + dlam) = W *ᵥ (u + du) + c ∧
        A *ᵥ (gamma + dgamma) + b = μ • (fun i ↦ (lam i)⁻¹ - (lam i)⁻¹ ^ 2 * dlam i) := Iff.rfl

/-- Equivalence of a dual barrier Newton step with the first-order
dual linearization `lam * (1 + newtonDir W c A b v μ)` of the log-domain update. -/
theorem dualBarrierStep_eq_newtonDir [DecidableEq ι] [DecidableEq κ]
    {W : Matrix ι ι ℝ} {c : ι → ℝ} {A : Matrix κ ι ℝ} {b : κ → ℝ}
    (hreg : IsRegularQP W c A b) {μ : ℝ} (hμ : 0 < μ)
    {gamma u : ι → ℝ} {lam : κ → ℝ} {dgamma du : ι → ℝ} {dlam : κ → ℝ} {v : κ → ℝ}
    (hlam_pos : ∀ i, 0 < lam i) (hlam_v : lam = Real.sqrt μ • vecExp v)
    (hstep : IsDualBarrierStep W c A b μ gamma u lam dgamma du dlam) :
    lam + dlam = lam * (1 + newtonDir W c A b v μ) ∧ dlam = lam * newtonDir W c A b v μ := by
  obtain ⟨hW, hdual, hcomp⟩ := hstep
  have hsq_pos : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
  have hsq_ne : Real.sqrt μ ≠ 0 := hsq_pos.ne'
  let gammaHat : ι → ℝ := gamma + dgamma
  let dHat : κ → ℝ := fun i ↦ (lam i)⁻¹ * dlam i
  have hnd1 : Real.sqrt μ • (Aᵀ *ᵥ (vecExp v + vecExp v * dHat)) = W *ᵥ gammaHat + c := by
    rw [← Matrix.mulVec_smul, ← hW, ← hdual]
    congr 1
    ext i
    have hli : lam i = Real.sqrt μ * Real.exp (v i) := by
      simpa [Pi.smul_apply, vecExp_apply, smul_eq_mul] using congr_fun hlam_v i
    simp only [Pi.smul_apply, Pi.add_apply, Pi.mul_apply, vecExp_apply, smul_eq_mul, dHat]
    calc
      Real.sqrt μ * (Real.exp (v i) + Real.exp (v i) * ((lam i)⁻¹ * dlam i)) =
          Real.sqrt μ * Real.exp (v i) + (Real.sqrt μ * Real.exp (v i)) * (lam i)⁻¹ * dlam i := by
        ring
      _ = lam i + lam i * (lam i)⁻¹ * dlam i := by rw [← hli]
      _ = lam i + dlam i := by rw [mul_inv_cancel₀ (hlam_pos i).ne', one_mul]
  have hnd2 : Real.sqrt μ • (vecExp (-v) - vecExp (-v) * dHat) = A *ᵥ gammaHat + b := by
    rw [hcomp]
    ext i
    have hli : lam i = Real.sqrt μ * Real.exp (v i) := by
      simpa [Pi.smul_apply, vecExp_apply, smul_eq_mul] using congr_fun hlam_v i
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, vecExp_apply,
      smul_eq_mul, dHat]
    rw [hli, Real.exp_neg]
    have hexp_ne : Real.exp (v i) ≠ 0 := (Real.exp_pos (v i)).ne'
    field_simp [hsq_ne, hexp_ne]
    rw [Real.sq_sqrt hμ.le]
    ring
  have hd_eq : dHat = newtonDir W c A b v μ :=
    ((isNewtonDirection_iff_eq hreg v hμ dHat gammaHat).mp ⟨hnd1, hnd2⟩).1
  have hdlam_eq : dlam = lam * newtonDir W c A b v μ := by
    ext i
    have hi : (lam i)⁻¹ * dlam i = newtonDir W c A b v μ i := congr_fun hd_eq i
    simp only [Pi.mul_apply]
    calc
      dlam i = lam i * ((lam i)⁻¹ * dlam i) := by
        rw [← mul_assoc, mul_inv_cancel₀ (hlam_pos i).ne', one_mul]
      _ = lam i * newtonDir W c A b v μ i := by rw [hi]
  refine ⟨?_, hdlam_eq⟩
  rw [hdlam_eq]
  ext i
  simp only [Pi.add_apply, Pi.mul_apply, Pi.one_apply]
  ring

/-- Equivalence between the damped dual barrier update `lam + α⁻¹ • dlam` and the log-domain
substitution `v ↦ log(exp(v) * (1 + α⁻¹ • d))`. -/
theorem dampedDualBarrier_eq_log_update {κ : Type*} {μ α : ℝ} {lam dlam v d : κ → ℝ}
    (hlam_v : lam = Real.sqrt μ • vecExp v) (hdlam : dlam = lam * d)
    (hpos : ∀ i, 0 < (vecExp v * (1 + α⁻¹ • d)) i) :
    lam + α⁻¹ • dlam = lam * (1 + α⁻¹ • d) ∧
      Real.sqrt μ • vecExp (fun i ↦ Real.log ((vecExp v * (1 + α⁻¹ • d)) i)) =
        lam + α⁻¹ • dlam := by
  have hstep_eq : lam + α⁻¹ • dlam = lam * (1 + α⁻¹ • d) := by
    rw [hdlam]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, Pi.one_apply, smul_eq_mul]
    ring
  refine ⟨hstep_eq, ?_⟩
  rw [hstep_eq, hlam_v]
  ext i
  have hposi : 0 < Real.exp (v i) * (1 + α⁻¹ • d) i := by
    simpa [Pi.mul_apply, vecExp_apply] using hpos i
  simp only [Pi.smul_apply, Pi.mul_apply, vecExp_apply, smul_eq_mul]
  rw [Real.exp_log hposi, ← mul_assoc]

end DualBarrier

section StepPositivityAndWitnesses

/-- Componentwise lower bound `ε ≤ (1 - α⁻¹ • d) i` and `ε ≤ (1 + α⁻¹ • d) i` when
`‖d‖ ≤ 1 - ε` and `1 ≤ α`. -/
theorem barrierStep_pos_of_norm_le_sub {κ : Type*} [Fintype κ] {d : κ → ℝ} {ε α : ℝ}
    (hα : 1 ≤ α) (hd : ‖d‖ ≤ 1 - ε) :
    (∀ i, ε ≤ (1 - α⁻¹ • d) i) ∧ (∀ i, ε ≤ (1 + α⁻¹ • d) i) := by
  have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one hα
  have hα_inv_nonneg : 0 ≤ α⁻¹ := inv_nonneg.mpr hα_pos.le
  have hα_inv_le_one : α⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hα
  have hbound : ∀ i : κ, |α⁻¹ * d i| ≤ 1 - ε := fun i ↦ by
    have hdi : |d i| ≤ 1 - ε := by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm d i).trans hd
    rw [abs_mul, abs_of_nonneg hα_inv_nonneg]
    calc
      α⁻¹ * |d i| ≤ 1 * (1 - ε) :=
        mul_le_mul hα_inv_le_one hdi (abs_nonneg _) zero_le_one
      _ = 1 - ε := one_mul _
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · have hi := (abs_le.mp (hbound i)).2
    simp only [Pi.sub_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  · have hi := (abs_le.mp (hbound i)).1
    simp only [Pi.add_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul]
    linarith

/-- Strict positivity of the logarithm arguments `exp(-v) * (1 - α⁻¹ • d)` and
`exp(v) * (1 + α⁻¹ • d)` when `‖d‖ ≤ 1 - ε`, `0 < ε`, and `1 ≤ α`. -/
theorem barrierStep_log_arg_pos_of_norm_le_sub {κ : Type*} [Fintype κ] (v : κ → ℝ)
    {d : κ → ℝ} {ε α : ℝ} (hε : 0 < ε) (hα : 1 ≤ α) (hd : ‖d‖ ≤ 1 - ε) :
    (∀ i, 0 < (vecExp (-v) * (1 - α⁻¹ • d)) i) ∧
      (∀ i, 0 < (vecExp v * (1 + α⁻¹ • d)) i) := by
  obtain ⟨hm, hp⟩ := barrierStep_pos_of_norm_le_sub hα hd
  refine ⟨fun i ↦ mul_pos (vecExp_pos (-v) i) (lt_of_lt_of_le hε (hm i)),
    fun i ↦ mul_pos (vecExp_pos v i) (lt_of_lt_of_le hε (hp i))⟩

private theorem regularQP_fin2_fin3 :
    IsRegularQP (Matrix.diagonal ![2, 1] : Matrix (Fin 2) (Fin 2) ℝ) ![1, 1]
      (!![1, 0; 0, 1; -1, -1] : Matrix (Fin 3) (Fin 2) ℝ) ![0, 0, 2] := by
  let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
  let c : Fin 2 → ℝ := ![1, 1]
  let A : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; -1, -1]
  let b : Fin 3 → ℝ := ![0, 0, 2]
  have hAx : ∀ y : Fin 2 → ℝ,
      (A *ᵥ y + b) 0 = y 0 ∧ (A *ᵥ y + b) 1 = y 1 ∧ (A *ᵥ y + b) 2 = -y 0 - y 1 + 2 := by
    intro y
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [A, b, dotProduct, Fin.sum_univ_two];
      ring
  have hW_pd : W.PosDef := Matrix.PosDef.diagonal fun i ↦ by
    fin_cases i <;> norm_num
  have hW_psd : W.PosSemidef := hW_pd.posSemidef
  have hstrict : ∃ (x : Fin 2 → ℝ) (s : Fin 3 → ℝ), (∀ i, 0 < s i) ∧ A *ᵥ x + b = s := by
    refine ⟨![1 / 2, 1 / 2], ![1 / 2, 1 / 2, 1], fun i ↦ by fin_cases i <;> norm_num, ?_⟩
    obtain ⟨h0, h1, h2⟩ := hAx ![1 / 2, 1 / 2]
    ext i
    fin_cases i
    · change (A *ᵥ ![1 / 2, 1 / 2] + b) 0 = 1 / 2
      rw [h0]; norm_num
    · change (A *ᵥ ![1 / 2, 1 / 2] + b) 1 = 1 / 2
      rw [h1]; norm_num
    · change (A *ᵥ ![1 / 2, 1 / 2] + b) 2 = 1
      rw [h2]; norm_num
  have hbdd : ∀ β : ℝ, Bornology.IsBounded
      {x : Fin 2 → ℝ | Optimization.qpObj W c x ≤ β ∧ Optimization.IsQPFeasible (-A) b x} := by
    intro β
    refine Metric.isBounded_closedBall (x := (0 : Fin 2 → ℝ)) (r := 2).subset fun x hx ↦ ?_
    have hfeas := (Optimization.isQPFeasible_neg_iff A b x).mp hx.2
    obtain ⟨h0, h1, h2⟩ := hAx x
    have hf0 : 0 ≤ (A *ᵥ x + b) 0 := by simpa [add_comm] using hfeas 0
    have hf1 : 0 ≤ (A *ᵥ x + b) 1 := by simpa [add_comm] using hfeas 1
    have hf2 : 0 ≤ (A *ᵥ x + b) 2 := by simpa [add_comm] using hfeas 2
    have hc0 : 0 ≤ x 0 := h0 ▸ hf0
    have hc1 : 0 ≤ x 1 := h1 ▸ hf1
    have hc2 : 0 ≤ -x 0 - x 1 + 2 := h2 ▸ hf2
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Real.norm_eq_abs, abs_le] <;>
      constructor <;>
      linarith
  have hgram : (Aᵀ * A + W).PosDef := by
    have hAA : (Aᵀ * A).PosSemidef := by
      have h1 : (Aᴴ * A).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
      rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h1
    rw [add_comm]
    exact hW_pd.add_posSemidef hAA
  exact ⟨hW_psd, hstrict, hbdd, hgram⟩

/-- Joint intended-domain non-vacuity witness for `IsRegularQP`: a
non-degenerate strictly convex quadratic program on `Fin 2` variables and `Fin 3` constraints
with `W = diag(2, 1)`, `c = (1, 1)`, simplex constraints `x₀ ≥ 0`, `x₁ ≥ 0`, `x₀ + x₁ ≤ 2`. -/
theorem exists_regularQP_witness_fin2_fin3 :
    ∃ (W : Matrix (Fin 2) (Fin 2) ℝ) (c : Fin 2 → ℝ)
      (A : Matrix (Fin 3) (Fin 2) ℝ) (b : Fin 3 → ℝ),
      IsRegularQP W c A b ∧ W ≠ 0 ∧ A ≠ 0 := by
  refine ⟨Matrix.diagonal ![2, 1], ![1, 1], !![1, 0; 0, 1; -1, -1], ![0, 0, 2],
    regularQP_fin2_fin3, ?_, ?_⟩
  · intro h0
    have h00 := congr_fun (congr_fun h0 0) 0
    simp at h00
  · intro h0
    have h00 := congr_fun (congr_fun h0 0) 0
    simp at h00

/-- Joint non-vacuity witness for `primalBarrierStep_eq_newtonDir` and
`dualBarrierStep_eq_newtonDir`: a
concrete non-degenerate `Fin 2 × Fin 3` regular QP with `μ > 0`, strictly positive `s` and `lam`
parameterized by `v`, simultaneous solutions of `IsPrimalBarrierStep` and `IsDualBarrierStep`,
and a nonzero log-domain Newton direction. -/
theorem exists_primalDualBarrierStep_witness :
    ∃ (W : Matrix (Fin 2) (Fin 2) ℝ) (c : Fin 2 → ℝ)
      (A : Matrix (Fin 3) (Fin 2) ℝ) (b : Fin 3 → ℝ)
      (μ : ℝ) (v : Fin 3 → ℝ) (x : Fin 2 → ℝ) (s lam : Fin 3 → ℝ)
      (dx : Fin 2 → ℝ) (ds dlam : Fin 3 → ℝ)
      (gamma u dgamma du : Fin 2 → ℝ) (dlam' : Fin 3 → ℝ),
      IsRegularQP W c A b ∧
      0 < μ ∧
      (∀ i, 0 < s i) ∧ s = Real.sqrt μ • vecExp (-v) ∧
      (∀ i, 0 < lam i) ∧ lam = Real.sqrt μ • vecExp v ∧
      IsPrimalBarrierStep W c A b μ x s lam dx ds dlam ∧
      IsDualBarrierStep W c A b μ gamma u lam dgamma du dlam' ∧
      newtonDir W c A b v μ ≠ 0 := by
  let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
  let c : Fin 2 → ℝ := ![1, 1]
  let A : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; -1, -1]
  let b : Fin 3 → ℝ := ![0, 0, 2]
  let μ : ℝ := 1
  let v : Fin 3 → ℝ := 0
  let s : Fin 3 → ℝ := Real.sqrt μ • vecExp (-v)
  let lam : Fin 3 → ℝ := Real.sqrt μ • vecExp v
  let d : Fin 3 → ℝ := newtonDir W c A b v μ
  let x' : Fin 2 → ℝ := newtonPoint W c A b v μ
  have hreg : IsRegularQP W c A b := regularQP_fin2_fin3
  have hnd : IsNewtonDirection W c A b v μ d x' :=
    isNewtonDirection_newtonDir hreg v zero_lt_one
  obtain ⟨hnd1, hnd2⟩ := isNewtonDirection_iff.mp hnd
  have hs_one : s = 1 := by
    ext i
    simp [s, μ, v, vecExp_apply]
  have hlam_one : lam = 1 := by
    ext i
    simp [lam, μ, v, vecExp_apply]
  have hs_pos : ∀ i, 0 < s i := fun i ↦ by rw [hs_one]; exact zero_lt_one
  have hlam_pos : ∀ i, 0 < lam i := fun i ↦ by rw [hlam_one]; exact zero_lt_one
  have hdual_eq : Aᵀ *ᵥ (lam + lam * d) = W *ᵥ (0 + x') + c := by
    rw [zero_add, ← hnd1, ← Matrix.mulVec_smul]
    congr 1
    ext i
    simp [lam, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hfeas_eq : s + -(s * d) = A *ᵥ (0 + x') + b := by
    rw [zero_add, ← hnd2]
    ext i
    simp [s, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hprimal : IsPrimalBarrierStep W c A b μ 0 s lam x' (-(s * d)) (lam * d) := by
    refine ⟨hdual_eq, hfeas_eq, ?_⟩
    ext i
    simp [μ, hs_one, hlam_one]
  have hdual : IsDualBarrierStep W c A b μ 0 0 lam x' x' (lam * d) := by
    refine ⟨rfl, hdual_eq, ?_⟩
    rw [← hfeas_eq]
    ext i
    simp [μ, hs_one, hlam_one]
    ring
  have hd_ne : d ≠ 0 := by
    intro hd0
    have hAx1 : A *ᵥ x' + b = 1 := by
      rw [← hnd2, hd0]
      ext i
      simp [μ, v, vecExp_apply]
    have h0 : x' 0 = 1 := by
      have hi := congr_fun hAx1 0
      simpa [A, b, dotProduct, Fin.sum_univ_two] using hi
    have h1 : x' 1 = 1 := by
      have hi := congr_fun hAx1 1
      simpa [A, b, dotProduct, Fin.sum_univ_two] using hi
    have h2 : -x' 0 - x' 1 + 2 = 1 := by
      have hi := congr_fun hAx1 2
      have hi' : -(x' 0) + -(x' 1) + 2 = 1 := by
        simpa [A, b, dotProduct, Fin.sum_univ_two] using hi
      linarith
    linarith
  exact ⟨W, c, A, b, μ, v, 0, s, lam, x', -(s * d), lam * d, 0, 0, x', x', lam * d,
    hreg, zero_lt_one, hs_pos, rfl, hlam_pos, rfl, hprimal, hdual, hd_ne⟩

/-- Compiling counterexample: on `Fin 1`
variables and `Fin 1` constraint with `W = 1`, `c = 0`, `A = 1`, `b = 0`, the instance
satisfies `IsRegularQP W c A b`, while at `v₀ = 0` we have `newtonDir W c A b v₀ μ = 0` for all
`0 < μ`, so the unclamped feasible-step set `{μ : ℝ | 0 < μ ∧ ‖newtonDir W c A b v₀ μ‖ ≤ 1}`
equals `Set.Ioi 0` and has `sInf` equal to `0`. -/
theorem errata_unclamped_longstep_sInf_zero :
    let W : Matrix (Fin 1) (Fin 1) ℝ := 1
    let c : Fin 1 → ℝ := 0
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let b : Fin 1 → ℝ := 0
    let v₀ : Fin 1 → ℝ := 0
    IsRegularQP W c A b ∧
      (∀ {μ : ℝ}, 0 < μ → newtonDir W c A b v₀ μ = 0) ∧
      {μ : ℝ | 0 < μ ∧ ‖newtonDir W c A b v₀ μ‖ ≤ 1} = Set.Ioi 0 ∧
      sInf {μ : ℝ | 0 < μ ∧ ‖newtonDir W c A b v₀ μ‖ ≤ 1} = 0 := by
  dsimp only
  have hW_psd : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef := Matrix.PosSemidef.one
  have hstrict : ∃ (x : Fin 1 → ℝ) (s : Fin 1 → ℝ),
      (∀ i, 0 < s i) ∧ (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ x + 0 = s :=
    ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ zero_lt_one, by simp⟩
  have hbdd : ∀ β : ℝ, Bornology.IsBounded
      {x : Fin 1 → ℝ |
        Optimization.qpObj (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 x ≤ β ∧
          Optimization.IsQPFeasible (-(1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 x} := by
    intro β
    let R : ℝ := Real.sqrt (2 * max β 0)
    refine Metric.isBounded_closedBall (x := (0 : Fin 1 → ℝ)) (r := R).subset fun x hx ↦ ?_
    have hobj := hx.1
    simp only [Optimization.qpObj_zero_grad, Matrix.one_mulVec, dotProduct,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hobj
    have hsq_le : (x 0) ^ 2 ≤ 2 * max β 0 := by
      have hmax : β ≤ max β 0 := le_max_left β 0
      nlinarith
    have habs_le : |x 0| ≤ R := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hsq_le
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    fin_cases i
    dsimp only [R]
    rw [Real.norm_eq_abs]
    exact habs_le
  have hgram :
      ((1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ * (1 : Matrix (Fin 1) (Fin 1) ℝ) + 1).PosDef := by
    have heq : (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ * (1 : Matrix (Fin 1) (Fin 1) ℝ) + 1 =
        (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j
      fin_cases i
      fin_cases j
      simp
      norm_num
    rw [heq]
    exact Matrix.PosDef.one.smul zero_lt_two
  have hreg : IsRegularQP (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 1 0 :=
    ⟨hW_psd, hstrict, hbdd, hgram⟩
  have hdir_zero : ∀ {μ : ℝ}, 0 < μ →
      newtonDir (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 μ = 0 := by
    intro μ hμ
    let xμ : Fin 1 → ℝ := fun _ ↦ Real.sqrt μ
    have hnd : IsNewtonDirection (1 : Matrix (Fin 1) (Fin 1) ℝ) 0
        (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 μ 0 xμ := by
      rw [isNewtonDirection_iff]
      constructor
      · ext i
        simp [vecExp_apply, xμ]
      · ext i
        simp [vecExp_apply, xμ]
    exact ((isNewtonDirection_iff_eq hreg 0 hμ 0 xμ).mp hnd).1.symm
  have hset_eq :
      {μ : ℝ | 0 < μ ∧
        ‖newtonDir (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 μ‖ ≤ 1} =
        Set.Ioi 0 := by
    ext μ
    simp only [mem_ofPred_eq, mem_Ioi]
    refine ⟨fun h ↦ h.1, fun hμ ↦ ⟨hμ, ?_⟩⟩
    rw [hdir_zero hμ, norm_zero]
    exact zero_le_one
  refine ⟨hreg, @hdir_zero, hset_eq, ?_⟩
  rw [hset_eq]
  exact csInf_eq_of_forall_ge_of_forall_gt_exists_lt ⟨1, zero_lt_one⟩ (fun x hx ↦ hx.le)
    (fun w hw ↦ ⟨w / 2, half_pos hw, half_lt_self hw⟩)

/-- Compiling counterexample: on `Fin 1`
variable and `Fin 2` constraints with `W = 0`, `c = ![1]`, `A = !![1; 1]`, `b = ![0, 1]`, and
`v = ![0, 1]`, the instance satisfies `IsRegularQP W c A b` while the long-step feasible-`μ` set
`{μ' : ℝ | 0 < μ' ∧ ‖newtonDir W c A b v μ'‖ ≤ 1}` is empty. -/
theorem exists_empty_longStep_feasibleMu_set :
    let W : Matrix (Fin 1) (Fin 1) ℝ := 0
    let c : Fin 1 → ℝ := ![1]
    let A : Matrix (Fin 2) (Fin 1) ℝ := !![1; 1]
    let b : Fin 2 → ℝ := ![0, 1]
    let v : Fin 2 → ℝ := ![0, 1]
    IsRegularQP W c A b ∧
      {μ' : ℝ | 0 < μ' ∧ ‖newtonDir W c A b v μ'‖ ≤ 1} = ∅ := by
  dsimp only
  let W : Matrix (Fin 1) (Fin 1) ℝ := 0
  let c : Fin 1 → ℝ := ![1]
  let A : Matrix (Fin 2) (Fin 1) ℝ := !![1; 1]
  let b : Fin 2 → ℝ := ![0, 1]
  let v : Fin 2 → ℝ := ![0, 1]
  have hAx : ∀ y : Fin 1 → ℝ, (A *ᵥ y + b) 0 = y 0 ∧ (A *ᵥ y + b) 1 = y 0 + 1 := by
    intro y
    refine ⟨?_, ?_⟩ <;> simp [A, b, dotProduct]
  have hW_psd : W.PosSemidef := Matrix.PosSemidef.zero
  have hstrict : ∃ (x : Fin 1 → ℝ) (s : Fin 2 → ℝ), (∀ i, 0 < s i) ∧ A *ᵥ x + b = s := by
    refine ⟨![1], ![1, 2], fun i ↦ by fin_cases i <;> norm_num, ?_⟩
    obtain ⟨h0, h1⟩ := hAx ![1]
    ext i
    fin_cases i
    · change (A *ᵥ ![1] + b) 0 = 1
      rw [h0]; norm_num
    · change (A *ᵥ ![1] + b) 1 = 2
      rw [h1]; norm_num
  have hbdd : ∀ β : ℝ, Bornology.IsBounded
      {x : Fin 1 → ℝ | Optimization.qpObj W c x ≤ β ∧ Optimization.IsQPFeasible (-A) b x} := by
    intro β
    refine Metric.isBounded_closedBall (x := (0 : Fin 1 → ℝ)) (r := max β 0).subset fun x hx ↦ ?_
    have hobj : x 0 ≤ β := by
      have h := hx.1
      simpa [W, c, Optimization.qpObj_def, dotProduct] using h
    have hfeas0 : 0 ≤ x 0 := by
      have hfeas : 0 ≤ (A *ᵥ x + b) 0 := by
        simpa [add_comm] using (Optimization.isQPFeasible_neg_iff A b x).mp hx.2 0
      exact (hAx x).1 ▸ hfeas
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (le_max_right β 0)]
    intro i
    fin_cases i
    change ‖x 0‖ ≤ max β 0
    rw [Real.norm_eq_abs, abs_of_nonneg hfeas0]
    exact hobj.trans (le_max_left β 0)
  have hgram : (Aᵀ * A + W).PosDef := by
    have heq : Aᵀ * A + W = (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j
      fin_cases i
      fin_cases j
      simp [A, W, Matrix.mul_apply, Fin.sum_univ_two]
      norm_num
    rw [heq]
    exact Matrix.PosDef.one.smul zero_lt_two
  have hreg : IsRegularQP W c A b := ⟨hW_psd, hstrict, hbdd, hgram⟩
  refine ⟨hreg, ?_⟩
  ext μ
  simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
  intro hμ
  let e : ℝ := Real.exp 1
  have he_gt_one : 1 < e := Real.one_lt_exp_iff.mpr zero_lt_one
  have he_pos : 0 < e := zero_lt_one.trans he_gt_one
  have hden_pos : 0 < 1 + e ^ 2 := by positivity
  have hsq_pos : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
  let xμ : Fin 1 → ℝ := ![2 * Real.sqrt μ * (1 + e) / (1 + e ^ 2) - 1]
  let dμ : Fin 2 → ℝ :=
    ![1 - 2 * (1 + e) / (1 + e ^ 2) + 1 / Real.sqrt μ, (1 - 2 * e - e ^ 2) / (1 + e ^ 2)]
  have hnd : IsNewtonDirection W c A b v μ dμ xμ := by
    rw [isNewtonDirection_iff]
    constructor
    · ext i; fin_cases i
      simp [W, c, A, v, dμ, xμ, Matrix.mulVec, dotProduct, Fin.sum_univ_two, vecExp_apply]
      field_simp [hden_pos.ne', hsq_pos.ne']; ring
    · ext i; fin_cases i
      · simp [A, b, v, dμ, xμ, vecExp_apply]
        field_simp [hden_pos.ne', hsq_pos.ne']; ring
      · simp [A, b, v, dμ, xμ, vecExp_apply, Real.exp_neg]
        field_simp [hden_pos.ne', he_pos.ne']; ring
  have hd_eq : newtonDir W c A b v μ = dμ :=
    ((isNewtonDirection_iff_eq hreg v hμ dμ xμ).mp hnd).1.symm
  have hd1_lt : dμ 1 < -1 := by
    change (1 - 2 * e - e ^ 2) / (1 + e ^ 2) < -1
    rw [div_lt_iff₀ hden_pos]; linarith
  have h1_lt_norm1 : 1 < ‖dμ 1‖ := by
    rw [Real.norm_eq_abs, abs_of_neg (by linarith)]; linarith
  rw [hd_eq]
  exact lt_of_lt_of_le h1_lt_norm1 (norm_le_pi_norm dμ 1)

end StepPositivityAndWitnesses

end Papers.arxiv_2212_02294
