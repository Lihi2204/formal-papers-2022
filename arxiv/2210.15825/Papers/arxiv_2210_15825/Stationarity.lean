module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto De Marchi, "Regularized Interior
   Point Methods for Constrained Optimization and Control", arXiv:2210.15825 (v1),
   https://arxiv.org/abs/2210.15825. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.JacobianHessian.Matrices
public import PaperLib.Optimization.NonlinearProgramming.AKKT
public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Mul

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Problem Setup, Euclidean Calculus Bridges, and Stationarity Concepts

Euclidean calculus helpers, standard-form nonlinear programming problem `(P)`, approximate KKT
($\varepsilon$-KKT) stationarity, KKT stationarity, and asymptotic KKT (AKKT) stationarity for
$\min_x \{ f(x) \mid c(x) = 0,\ x \ge 0 \}$ (`arXiv:2210.15825v1`).

## Main declarations

- Euclidean calculus: `vecMin`, `continuous_vecMin`, `vecMin_eq_zero_iff`, `abs_min_le_norm_vecMin`,
  `min_le_norm_vecMin`, `hasGradientAt_coord`, `euclideanJacobian`,
  `euclideanJacobian_apply_of_differentiableAt`, `fderiv_eq_euclideanJacobian_mulVec`,
  `adjoint_fderiv_eq_euclideanJacobian_transpose_mulVec`,
  `adjoint_fderiv_eq_sum_smul_gradient`, `hasGradientAt_half_norm_sq_comp`,
  `gradient_half_norm_sq_comp`, `continuous_adjoint_fderiv`.
- Problem `(P)` & feasibility: `stdConstrainedNLP`, `IsNLPFeasible`, `IsNLPStrictlyFeasible`,
  `isNLPFeasible_iff_stdConstrainedNLP`.
- Stationarity concepts: `IsEpsKKTTriple`, `IsEpsKKTStationary`, `IsKKTStationary`,
  `isKKTStationary_iff`, `isKKTStationary_iff_exists_isKKTPoint`,
  `exists_epsKKTStationary_tendsto_not_isKKTStationary`, `IsAKKTStationary`,
  `IsKKTStationary.isAKKTStationary`, `isAKKTStationary_iff_isAKKTPoint`,
  `isAKKTStationary_of_isLocalMinOn`.

## Source correspondence

Formalizes Section 1 (`\label{eq:P}` and Notation) and Section 2 (`TeX/Text/preliminaries.tex`) of
`arXiv:2210.15825v1`:
- `TeX/Text/introduction.tex`, `\label{eq:P}` and Notation: `vecMin`, `euclideanJacobian`,
  `stdConstrainedNLP`.
- `TeX/Text/preliminaries.tex`, Feasibility (lines 3–5): `IsNLPFeasible`, `IsNLPStrictlyFeasible`.
- `TeX/Text/preliminaries.tex`, `\label{defn:epsKKTstationary}` and `\label{eq:epsKKTstationary}`:
  `IsEpsKKTTriple`, `IsEpsKKTStationary`, `IsKKTStationary`, `isKKTStationary_iff`,
  `isKKTStationary_iff_exists_isKKTPoint`.
- `TeX/Text/preliminaries.tex`, line 25 remark:
  `exists_epsKKTStationary_tendsto_not_isKKTStationary`.
- `TeX/Text/preliminaries.tex`, `\label{defn:asympKKTstationary}` and
  `\label{eq:asympKKTstationary}`: `IsAKKTStationary`, `IsKKTStationary.isAKKTStationary`.
- `TeX/Text/preliminaries.tex`, line 36 (citing Birgin–Martínez Theorem 3.1):
  `isAKKTStationary_of_isLocalMinOn`.

## Formalization notes

None.
-/

@[expose] public section

open Filter Set Matrix
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff

namespace Papers.arxiv_2210_15825

/-! ### 1. Componentwise Minimum and Euclidean Jacobian Calculus -/

section VecMinBasic
variable {ι : Type*}

/-- Componentwise minimum $\min\{u, v\}$ on `EuclideanSpace ℝ ι`. -/
noncomputable def vecMin (u v : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i ↦ min (u.ofLp i) (v.ofLp i))
theorem vecMin_def (u v : EuclideanSpace ℝ ι) :
    vecMin u v = WithLp.toLp 2 (fun i ↦ min (u.ofLp i) (v.ofLp i)) := rfl
@[simp, grind =] theorem vecMin_apply (u v : EuclideanSpace ℝ ι) (i : ι) :
    (vecMin u v).ofLp i = min (u.ofLp i) (v.ofLp i) := rfl

/-- Joint continuity of `(u, v) ↦ vecMin u v` on `EuclideanSpace ℝ ι`. -/
theorem continuous_vecMin :
    Continuous (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ vecMin p.1 p.2) :=
  (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).comp <| continuous_pi fun i ↦
    (((continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp continuous_fst))).min
      ((continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd))

/-- Complementarity characterization: `vecMin u v = 0` iff `0 ≤ u_i`, `0 ≤ v_i`, and `u_i v_i = 0`
for all `i`. -/
theorem vecMin_eq_zero_iff {u v : EuclideanSpace ℝ ι} :
    vecMin u v = 0 ↔ ∀ i, 0 ≤ u.ofLp i ∧ 0 ≤ v.ofLp i ∧ u.ofLp i * v.ofLp i = 0 := by
  rw [PiLp.ext_iff]; refine forall_congr' fun i ↦ ?_
  rw [vecMin_apply, WithLp.ofLp_zero, Pi.zero_apply]
  refine ⟨fun h ↦ ⟨h ▸ min_le_left _ _, h ▸ min_le_right _ _, ?_⟩, fun ⟨hu, hv, huv⟩ ↦ ?_⟩
  · rcases min_choice (u.ofLp i) (v.ofLp i) with hm | hm <;> simp [hm.symm.trans h]
  · rcases mul_eq_zero.1 huv with hu0 | hv0
    · rw [hu0, min_eq_left hv]
    · rw [hv0, min_eq_right hu]
end VecMinBasic

section VecMinNormed
variable {ι : Type*} [Fintype ι] (u v : EuclideanSpace ℝ ι) (i : ι)

/-- Coordinate absolute-value bound $|\min\{u_i, v_i\}| \le \|\min\{u, v\}\|$. -/
theorem abs_min_le_norm_vecMin : |min (u.ofLp i) (v.ofLp i)| ≤ ‖vecMin u v‖ := by
  simpa [Real.norm_eq_abs, vecMin_apply] using PiLp.norm_apply_le (vecMin u v) i

/-- Coordinate upper bound $\min\{u_i, v_i\} \le \|\min\{u, v\}\|$. -/
theorem min_le_norm_vecMin : min (u.ofLp i) (v.ofLp i) ≤ ‖vecMin u v‖ :=
  (le_abs_self _).trans (abs_min_le_norm_vecMin u v i)
end VecMinNormed

private lemma sum_ofLp_smul_single {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) :
    ∑ j : Fin k, v.ofLp j • EuclideanSpace.single j (1 : ℝ) = v := by ext j; simp [Pi.single_apply]

/-- Gradient of the `j`-th coordinate projection `w ↦ w.ofLp j` on `EuclideanSpace ℝ (Fin k)`. -/
theorem hasGradientAt_coord {k : ℕ} (j : Fin k) (x : EuclideanSpace ℝ (Fin k)) :
    HasGradientAt (fun w : EuclideanSpace ℝ (Fin k) ↦ w.ofLp j)
      (EuclideanSpace.single j (1 : ℝ)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let p : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) j
  have hproj : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin k) ↦ w.ofLp j) p x := p.hasFDerivAt
  convert hproj using 1; ext v; simp [p, EuclideanSpace.inner_single_left]

section EuclideanJacobianDefs
variable {n m : ℕ} (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
  (x : EuclideanSpace ℝ (Fin n))

/-- Coordinate Jacobian matrix $\nabla c(x) \in \mathbb{R}^{m \times n}$ at `x`. -/
noncomputable abbrev euclideanJacobian : Matrix (Fin m) (Fin n) ℝ :=
  CalculusMatrix.euclideanJacobianMat c x
theorem euclideanJacobian_def :
    euclideanJacobian c x = CalculusMatrix.euclideanJacobianMat c x := rfl
theorem euclideanJacobian_apply (i : Fin m) (j : Fin n) :
    euclideanJacobian c x i j = fderiv ℝ c x (EuclideanSpace.single j (1 : ℝ)) i :=
  CalculusMatrix.euclideanJacobianMat_apply c x i j
end EuclideanJacobianDefs

section EuclideanJacobianDiff
variable {n m : ℕ} {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
  {x : EuclideanSpace ℝ (Fin n)}

private lemma fderiv_coord_comp (hc : DifferentiableAt ℝ c x) (i : Fin m) :
    fderiv ℝ (fun z ↦ (c z).ofLp i) x = (EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ c x) :=
  ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hc.hasFDerivAt).fderiv

/-- Entrywise coordinate-fderiv identity for `euclideanJacobian c x` when `c` is differentiable
at `x`. -/
theorem euclideanJacobian_apply_of_differentiableAt (hc : DifferentiableAt ℝ c x)
    (i : Fin m) (j : Fin n) :
    euclideanJacobian c x i j =
      fderiv ℝ (fun z ↦ (c z).ofLp i) x (EuclideanSpace.single j (1 : ℝ)) := by
  rw [euclideanJacobian_apply, fderiv_coord_comp hc i]; rfl

/-- Matrix-vector representation `(fderiv ℝ c x v).ofLp = euclideanJacobian c x *ᵥ v.ofLp`. -/
theorem fderiv_eq_euclideanJacobian_mulVec
    (v : EuclideanSpace ℝ (Fin n)) : (fderiv ℝ c x v).ofLp = euclideanJacobian c x *ᵥ v.ofLp :=
  (CalculusMatrix.euclideanJacobianMat_mulVec c x v).symm

/-- Adjoint-transpose identity `((fderiv ℝ c x).adjoint y).ofLp = (euclideanJacobian c x)ᵀ *ᵥ y`. -/
theorem adjoint_fderiv_eq_euclideanJacobian_transpose_mulVec
    (y : EuclideanSpace ℝ (Fin m)) :
    ((fderiv ℝ c x).adjoint y).ofLp = (euclideanJacobian c x)ᵀ *ᵥ y.ofLp := by
  have hadj : (fderiv ℝ c x).adjoint y =
      WithLp.toLp 2 ((euclideanJacobian c x)ᵀ *ᵥ y.ofLp) := by
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, PiLp.inner_apply]
    simp only [Real.inner_apply]
    have hL : (∑ i : Fin m, y i * (fderiv ℝ c x v) i) =
        y.ofLp ⬝ᵥ (CalculusMatrix.euclideanJacobianMat c x *ᵥ v.ofLp) := by
      rw [CalculusMatrix.euclideanJacobianMat_mulVec, dotProduct]
    have hR : (∑ j : Fin n, (WithLp.toLp 2 ((euclideanJacobian c x)ᵀ *ᵥ y.ofLp)) j * v j) =
        v.ofLp ⬝ᵥ ((euclideanJacobian c x)ᵀ *ᵥ y.ofLp) := by
      rw [dotProduct]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [hL, hR, dotProduct_transpose_mulVec]
  exact congrArg WithLp.ofLp hadj

/-- Decomposition `(fderiv ℝ c x).adjoint y = ∑ i, y_i • ∇ c_i(x)` when `c` is differentiable. -/
theorem adjoint_fderiv_eq_sum_smul_gradient (hc : DifferentiableAt ℝ c x)
    (y : EuclideanSpace ℝ (Fin m)) :
    (fderiv ℝ c x).adjoint y = ∑ i : Fin m, y.ofLp i • ∇ (fun z ↦ (c z).ofLp i) x := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hgrad : ⟪∇ (fun z ↦ (c z).ofLp i) x, v⟫_ℝ = fderiv ℝ (fun z ↦ (c z).ofLp i) x v :=
    InnerProductSpace.toDual_symm_apply
  rw [real_inner_smul_left, hgrad, fderiv_coord_comp hc i, ContinuousLinearMap.comp_apply,
    RCLike.inner_apply, conj_trivial]; exact mul_comm _ _

/-- Gradient rule `HasGradientAt` for `z ↦ (1 / 2) * ‖c z‖ ^ 2` when `c` is differentiable at `x`.
-/
theorem hasGradientAt_half_norm_sq_comp (hc : DifferentiableAt ℝ c x) :
    HasGradientAt (fun z ↦ (1 / 2 : ℝ) * ‖c z‖ ^ 2) ((fderiv ℝ c x).adjoint (c x)) x := by
  have heq : (fun z ↦ (1 / 2 : ℝ) * ‖c z‖ ^ 2) =
      fun z ↦ ∑ i : Fin m, (1 / 2 : ℝ) * ((c z).ofLp i) ^ 2 := by
    ext z; rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  rw [heq, adjoint_fderiv_eq_sum_smul_gradient hc (c x), hasGradientAt_iff_hasFDerivAt, map_sum]
  refine HasFDerivAt.fun_sum fun i _ ↦ ?_
  have hci : DifferentiableAt ℝ (fun z ↦ (c z).ofLp i) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hc
  have hsq := ((hasGradientAt_iff_hasFDerivAt.1 hci.hasGradientAt).pow 2).const_mul (1 / 2 : ℝ)
  convert hsq using 1; ext v; simp only [smul_apply, map_smul, smul_eq_mul]; ring

/-- Formula `∇ (fun z ↦ (1 / 2) * ‖c z‖ ^ 2) x = (fderiv ℝ c x).adjoint (c x)`. -/
theorem gradient_half_norm_sq_comp (hc : DifferentiableAt ℝ c x) :
    ∇ (fun z ↦ (1 / 2 : ℝ) * ‖c z‖ ^ 2) x = (fderiv ℝ c x).adjoint (c x) :=
  (hasGradientAt_half_norm_sq_comp hc).gradient
end EuclideanJacobianDiff

/-- Joint continuity of `(x, y) ↦ (fderiv ℝ c x).adjoint y` when `c` is $C^1$. -/
theorem continuous_adjoint_fderiv {n m : ℕ}
    {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hc : ContDiff ℝ 1 c) :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      (fderiv ℝ c p.1).adjoint p.2) :=
  isBoundedBilinearMap_apply.continuous.comp
    (((ContinuousLinearMap.adjoint.continuous.comp (hc.continuous_fderiv one_ne_zero)).comp
      continuous_fst).prodMk continuous_snd)

/-! ### 2. Problem `(P)` and Optimality / Stationarity Concepts -/

section StdNLP
variable {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
  (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))

/-- Standard-form nonlinear program $\min_x \{ f(x) \mid c(x) = 0,\ x \ge 0 \}$. -/
def stdConstrainedNLP :
    Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin n)) (Fin m) (Fin n) :=
  ⟨f, fun i x ↦ (c x).ofLp i, fun j x ↦ x.ofLp j⟩
theorem stdConstrainedNLP_def :
    stdConstrainedNLP f c = ⟨f, fun i x ↦ (c x).ofLp i, fun j x ↦ x.ofLp j⟩ := rfl
@[simp, grind =] theorem stdConstrainedNLP_obj : (stdConstrainedNLP f c).obj = f := rfl
@[simp, grind =] theorem stdConstrainedNLP_eqCon (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) :
    (stdConstrainedNLP f c).eqCon i x = (c x).ofLp i := rfl
@[simp, grind =] theorem stdConstrainedNLP_ineqCon (j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    (stdConstrainedNLP f c).ineqCon j x = x.ofLp j := rfl
end StdNLP

section FeasibilityDefs
variable {n m : ℕ} (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
  (x : EuclideanSpace ℝ (Fin n))

/-- Primal feasibility for $\min_x \{ f(x) \mid c(x) = 0,\ x \ge 0 \}$: $x \ge 0$ and $c(x) = 0$. -/
def IsNLPFeasible : Prop := (∀ i, 0 ≤ x.ofLp i) ∧ c x = 0
theorem isNLPFeasible_def : IsNLPFeasible c x = ((∀ i, 0 ≤ x.ofLp i) ∧ c x = 0) := rfl
/-- Strict feasibility for $\min_x \{ f(x) \mid c(x) = 0,\ x \ge 0 \}$: $x > 0$ and $c(x) = 0$. -/
def IsNLPStrictlyFeasible : Prop := (∀ i, 0 < x.ofLp i) ∧ c x = 0
theorem isNLPStrictlyFeasible_def :
    IsNLPStrictlyFeasible c x = ((∀ i, 0 < x.ofLp i) ∧ c x = 0) := rfl
end FeasibilityDefs

section FeasibilityLemmas
variable {n m : ℕ} {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
  {x : EuclideanSpace ℝ (Fin n)}
@[simp, grind =] theorem isNLPFeasible_iff :
    IsNLPFeasible c x ↔ (∀ i, 0 ≤ x.ofLp i) ∧ c x = 0 := Iff.rfl
theorem IsNLPFeasible.nonneg (h : IsNLPFeasible c x) (i : Fin n) : 0 ≤ x.ofLp i := h.1 i
theorem IsNLPFeasible.eq_zero (h : IsNLPFeasible c x) : c x = 0 := h.2
@[simp, grind =] theorem isNLPStrictlyFeasible_iff :
    IsNLPStrictlyFeasible c x ↔ (∀ i, 0 < x.ofLp i) ∧ c x = 0 := Iff.rfl
/-- Every strictly feasible point is feasible. -/
theorem IsNLPStrictlyFeasible.isNLPFeasible (h : IsNLPStrictlyFeasible c x) : IsNLPFeasible c x :=
  ⟨fun i ↦ (h.1 i).le, h.2⟩
end FeasibilityLemmas

/-- Equivalence between `IsNLPFeasible c x` and `(stdConstrainedNLP f c).IsFeasible x`. -/
theorem isNLPFeasible_iff_stdConstrainedNLP {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    IsNLPFeasible c x ↔ (stdConstrainedNLP f c).IsFeasible x := by
  rw [isNLPFeasible_iff, Optimization.NonlinearProgram.isFeasible_iff, and_comm]
  refine and_congr ?_ Iff.rfl; rw [PiLp.ext_iff]; simp

section StationarityDefs
variable {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
  (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))

/-- Primal-dual $\varepsilon$-KKT stationarity conditions for $(x, y, z)$ with tolerance `ε`. -/
def IsEpsKKTTriple (ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin n)) : Prop :=
  ‖∇ f x + (fderiv ℝ c x).adjoint y + z‖ ≤ ε ∧ ‖c x‖ ≤ ε ∧
    (∀ i, -ε ≤ x.ofLp i) ∧ (∀ i, z.ofLp i ≤ ε) ∧ (∀ i, min (x.ofLp i) (-z.ofLp i) ≤ ε)
theorem isEpsKKTTriple_def (ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin n)) : IsEpsKKTTriple f c ε x y z =
      (‖∇ f x + (fderiv ℝ c x).adjoint y + z‖ ≤ ε ∧ ‖c x‖ ≤ ε ∧
        (∀ i, -ε ≤ x.ofLp i) ∧ (∀ i, z.ofLp i ≤ ε) ∧ (∀ i, min (x.ofLp i) (-z.ofLp i) ≤ ε)) := rfl

/-- Approximate KKT stationarity at `x`: existence of `(y, z)` forming an `ε`-KKT triple. -/
def IsEpsKKTStationary (ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ (y : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin n)), IsEpsKKTTriple f c ε x y z
theorem isEpsKKTStationary_def (ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    IsEpsKKTStationary f c ε x = ∃ y z, IsEpsKKTTriple f c ε x y z := rfl

/-- Exact KKT stationarity (`ε = 0` specialization of `IsEpsKKTStationary`). -/
def IsKKTStationary (x : EuclideanSpace ℝ (Fin n)) : Prop := IsEpsKKTStationary f c 0 x
theorem isKKTStationary_def (x : EuclideanSpace ℝ (Fin n)) :
    IsKKTStationary f c x = IsEpsKKTStationary f c 0 x := rfl

/-- Asymptotic KKT (AKKT) stationarity at a feasible point `xStar`. -/
def IsAKKTStationary (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  IsNLPFeasible c xStar ∧
    ∃ (xSeq zSeq : ℕ → EuclideanSpace ℝ (Fin n)) (ySeq : ℕ → EuclideanSpace ℝ (Fin m)),
      Tendsto xSeq atTop (𝓝 xStar) ∧
      Tendsto (fun k ↦ ∇ f (xSeq k) + (fderiv ℝ c (xSeq k)).adjoint (ySeq k) + zSeq k)
        atTop (𝓝 0) ∧ Tendsto (fun k ↦ vecMin (xSeq k) (-zSeq k)) atTop (𝓝 0)
theorem isAKKTStationary_def (xStar : EuclideanSpace ℝ (Fin n)) : IsAKKTStationary f c xStar =
    (IsNLPFeasible c xStar ∧
      ∃ (xSeq zSeq : ℕ → EuclideanSpace ℝ (Fin n)) (ySeq : ℕ → EuclideanSpace ℝ (Fin m)),
        Tendsto xSeq atTop (𝓝 xStar) ∧
        Tendsto (fun k ↦ ∇ f (xSeq k) + (fderiv ℝ c (xSeq k)).adjoint (ySeq k) + zSeq k)
          atTop (𝓝 0) ∧ Tendsto (fun k ↦ vecMin (xSeq k) (-zSeq k)) atTop (𝓝 0)) := rfl
end StationarityDefs

section StationarityTheory
variable {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}

@[simp, grind =] theorem isEpsKKTTriple_iff {ε : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin m)} {z : EuclideanSpace ℝ (Fin n)} :
    IsEpsKKTTriple f c ε x y z ↔ ‖∇ f x + (fderiv ℝ c x).adjoint y + z‖ ≤ ε ∧ ‖c x‖ ≤ ε ∧
      (∀ i, -ε ≤ x.ofLp i) ∧ (∀ i, z.ofLp i ≤ ε) ∧ (∀ i, min (x.ofLp i) (-z.ofLp i) ≤ ε) := Iff.rfl
/-- Any $\varepsilon$-KKT triple has nonnegative tolerance `0 ≤ ε`. -/
theorem IsEpsKKTTriple.eps_nonneg {ε : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin m)} {z : EuclideanSpace ℝ (Fin n)}
    (h : IsEpsKKTTriple f c ε x y z) : 0 ≤ ε := (norm_nonneg _).trans h.1
/-- Monotonicity of `IsEpsKKTTriple` in the tolerance `ε`. -/
theorem IsEpsKKTTriple.mono {ε₁ ε₂ : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin m)} {z : EuclideanSpace ℝ (Fin n)}
    (h : IsEpsKKTTriple f c ε₁ x y z) (hε : ε₁ ≤ ε₂) : IsEpsKKTTriple f c ε₂ x y z :=
  ⟨h.1.trans hε, h.2.1.trans hε, fun i ↦ (neg_le_neg hε).trans (h.2.2.1 i),
    fun i ↦ (h.2.2.2.1 i).trans hε, fun i ↦ (h.2.2.2.2 i).trans hε⟩
@[simp, grind =] theorem isEpsKKTStationary_iff {ε : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    IsEpsKKTStationary f c ε x ↔ ∃ y z, IsEpsKKTTriple f c ε x y z := Iff.rfl

/-- Exact characterization of `IsKKTStationary` via primal feasibility, `z ≤ 0`, complementarity
`vecMin x (-z) = 0`, and vanishing Lagrangian gradient. -/
theorem isKKTStationary_iff {x : EuclideanSpace ℝ (Fin n)} : IsKKTStationary f c x ↔
    IsNLPFeasible c x ∧ ∃ (y : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin n)),
      (∀ i, z.ofLp i ≤ 0) ∧ vecMin x (-z) = 0 ∧ ∇ f x + (fderiv ℝ c x).adjoint y + z = 0 := by
  rw [isKKTStationary_def, isEpsKKTStationary_iff]
  refine ⟨fun ⟨y, z, hstat, hc, hx, hz, hcompl⟩ ↦ ?_,
    fun ⟨⟨hx, hc⟩, y, z, hz, hcompl, hstat⟩ ↦ ⟨y, z, ?_⟩⟩
  · have hx0 : ∀ i, 0 ≤ x.ofLp i := fun i ↦ by simpa using hx i
    have hvmin : vecMin x (-z) = 0 := by
      ext i; rw [vecMin_apply]
      exact le_antisymm (by simpa using hcompl i) (le_min (hx0 i) (neg_nonneg.2 (hz i)))
    exact ⟨⟨hx0, norm_le_zero_iff.1 hc⟩, y, z, hz, hvmin, norm_le_zero_iff.1 hstat⟩
  · refine ⟨by simp [hstat], by simp [hc], fun i ↦ by simpa using hx i, hz, fun i ↦ ?_⟩
    have hi : min (x.ofLp i) (-z.ofLp i) = 0 := by
      simpa [vecMin_apply] using congr_arg (fun w : EuclideanSpace ℝ (Fin n) ↦ w.ofLp i) hcompl
    exact hi.le

/-- Equivalence between `IsKKTStationary f c x` and `NonlinearProgram.IsKKTPoint` for
`stdConstrainedNLP f c` (identifying multipliers via `y = -μ` and `z = -lam`). -/
theorem isKKTStationary_iff_exists_isKKTPoint {x : EuclideanSpace ℝ (Fin n)}
    (hc : DifferentiableAt ℝ c x) : IsKKTStationary f c x ↔
      ∃ (μ : Fin m → ℝ) (lam : Fin n → ℝ), (stdConstrainedNLP f c).IsKKTPoint x μ lam := by
  rw [isKKTStationary_iff, isNLPFeasible_iff_stdConstrainedNLP f c x]
  have heq_fn : ∀ i : Fin m, (stdConstrainedNLP f c).eqCon i = fun z ↦ (c z).ofLp i :=
    fun i ↦ funext (stdConstrainedNLP_eqCon f c i)
  have hgrad_ineq : ∀ j : Fin n, ∇ ((stdConstrainedNLP f c).ineqCon j) x =
      EuclideanSpace.single j (1 : ℝ) := fun j ↦ (hasGradientAt_coord j x).gradient
  refine ⟨fun ⟨hfeas, y, z, hz, hvmin, hstat⟩ ↦ ⟨fun i ↦ -y.ofLp i, fun j ↦ -z.ofLp j, ?_⟩,
    fun ⟨μ, lam, hkkt⟩ ↦ ?_⟩
  · rw [Optimization.NonlinearProgram.isKKTPoint_iff_gradient]
    have hcompl := vecMin_eq_zero_iff.1 hvmin
    refine ⟨hfeas, fun j ↦ neg_nonneg.2 (hz j),
      fun j ↦ by simpa [mul_comm] using (hcompl j).2.2, ?_⟩
    have hadj : (fderiv ℝ c x).adjoint y =
        -∑ i : Fin m, (-y.ofLp i) • ∇ ((stdConstrainedNLP f c).eqCon i) x := by
      rw [adjoint_fderiv_eq_sum_smul_gradient hc y, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [heq_fn i, neg_smul, neg_neg]
    have hz_sum : z = -∑ j : Fin n, (-z.ofLp j) • ∇ ((stdConstrainedNLP f c).ineqCon j) x := by
      rw [← Finset.sum_neg_distrib]; simpa [hgrad_ineq] using (sum_ofLp_smul_single z).symm
    rw [stdConstrainedNLP_obj]; rw [hadj, hz_sum] at hstat; abel_nf at hstat ⊢; exact hstat
  · rw [Optimization.NonlinearProgram.isKKTPoint_iff_gradient] at hkkt
    obtain ⟨hfeas, hlam_nonneg, hcompl, hstat⟩ := hkkt
    have hfeas' : IsNLPFeasible c x := (isNLPFeasible_iff_stdConstrainedNLP f c x).2 hfeas
    let y : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i ↦ -μ i)
    let z : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun j ↦ -lam j)
    refine ⟨hfeas, y, z, fun j ↦ by simp [z, hlam_nonneg j],
      vecMin_eq_zero_iff.2 fun j ↦ ⟨hfeas'.nonneg j, by simp [z, hlam_nonneg j],
        by simpa [z, mul_comm] using hcompl j⟩, ?_⟩
    have hadj : (fderiv ℝ c x).adjoint y =
        -∑ i : Fin m, μ i • ∇ ((stdConstrainedNLP f c).eqCon i) x := by
      rw [adjoint_fderiv_eq_sum_smul_gradient hc y, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [heq_fn i]; simp [y]
    have hz_sum : z = -∑ j : Fin n, lam j • ∇ ((stdConstrainedNLP f c).ineqCon j) x := by
      ext j; simp [z, hgrad_ineq, Pi.single_apply]
    rw [hadj, hz_sum]; rw [stdConstrainedNLP_obj] at hstat; abel_nf at hstat ⊢; exact hstat

@[simp, grind =] theorem isAKKTStationary_iff {xStar : EuclideanSpace ℝ (Fin n)} :
    IsAKKTStationary f c xStar ↔
      IsNLPFeasible c xStar ∧
        ∃ (xSeq zSeq : ℕ → EuclideanSpace ℝ (Fin n)) (ySeq : ℕ → EuclideanSpace ℝ (Fin m)),
          Tendsto xSeq atTop (𝓝 xStar) ∧
          Tendsto (fun k ↦ ∇ f (xSeq k) + (fderiv ℝ c (xSeq k)).adjoint (ySeq k) + zSeq k)
            atTop (𝓝 0) ∧ Tendsto (fun k ↦ vecMin (xSeq k) (-zSeq k)) atTop (𝓝 0) := Iff.rfl

/-- Every KKT stationary point is AKKT stationary (via constant primal-dual sequences). -/
theorem IsKKTStationary.isAKKTStationary {xStar : EuclideanSpace ℝ (Fin n)}
    (h : IsKKTStationary f c xStar) : IsAKKTStationary f c xStar := by
  obtain ⟨hfeas, y, z, _, hvmin, hstat⟩ := isKKTStationary_iff.1 h
  exact ⟨hfeas, fun _ ↦ xStar, fun _ ↦ z, fun _ ↦ y, tendsto_const_nhds,
    by simp [hstat], by simp [hvmin]⟩

/-- Equivalence between `IsAKKTStationary f c xStar` and `NonlinearProgram.IsAKKTPoint` for
`stdConstrainedNLP f c` when `c` is $C^1$ near `xStar` (or `ContDiff ℝ 1 c`). -/
theorem isAKKTStationary_iff_isAKKTPoint {xStar : EuclideanSpace ℝ (Fin n)}
    (hc : ContDiff ℝ 1 c) :
    IsAKKTStationary f c xStar ↔ (stdConstrainedNLP f c).IsAKKTPoint xStar := by
  rw [isAKKTStationary_iff, Optimization.NonlinearProgram.isAKKTPoint_iff_gradient,
    isNLPFeasible_iff_stdConstrainedNLP f c xStar]
  refine and_congr_right fun hfeas ↦ ?_
  have hfeas' : IsNLPFeasible c xStar := (isNLPFeasible_iff_stdConstrainedNLP f c xStar).2 hfeas
  have heq_fn : ∀ i : Fin m, (stdConstrainedNLP f c).eqCon i = fun z ↦ (c z).ofLp i :=
    fun i ↦ funext (stdConstrainedNLP_eqCon f c i)
  have hgrad_ineq : ∀ j : Fin n, ∇ ((stdConstrainedNLP f c).ineqCon j) =
      fun _ ↦ EuclideanSpace.single j (1 : ℝ) :=
    fun j ↦ funext fun x ↦ (hasGradientAt_coord j x).gradient
  constructor
  · rintro ⟨xSeq, zSeq, ySeq, hx_tend, hstat, hcomp⟩
    let μSeq : ℕ → Fin m → ℝ := fun k i ↦ -(ySeq k).ofLp i
    let lamSeq : ℕ → Fin n → ℝ := fun k j ↦ max 0 (-(zSeq k).ofLp j)
    refine ⟨xSeq, μSeq, lamSeq, hx_tend, fun k j ↦ le_max_left 0 _, ?_, fun j ↦ ?_⟩
    · have hz_pos_tend : Tendsto
          (fun k ↦ WithLp.toLp 2 (fun j : Fin n ↦ max 0 ((zSeq k).ofLp j))) atTop (𝓝 0) := by
        rw [show (0 : EuclideanSpace ℝ (Fin n)) = WithLp.toLp 2 0 from rfl]
        refine (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).continuousAt.tendsto.comp
          (tendsto_pi_nhds.2 fun j ↦ ?_)
        have hxj : Tendsto (fun k ↦ (xSeq k).ofLp j) atTop (𝓝 (xStar.ofLp j)) :=
          ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).continuousAt.tendsto.comp hx_tend
        have hminj : Tendsto (fun k ↦ min ((xSeq k).ofLp j) (-(zSeq k).ofLp j)) atTop (𝓝 0) := by
          have h0 :=
            ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).continuousAt.tendsto.comp hcomp
          rw [show (((fun p : Fin n → ℝ ↦ p j) ∘ WithLp.ofLp) 0) = 0 by simp] at h0
          exact h0.congr fun k ↦ by simp [vecMin_apply]
        have hupper : Tendsto (fun k ↦
            max 0 (-min ((xSeq k).ofLp j) (-(zSeq k).ofLp j)) +
              max 0 (-(xSeq k).ofLp j)) atTop (𝓝 0) := by
          have h1 : Tendsto (fun k ↦ max 0 (-min ((xSeq k).ofLp j) (-(zSeq k).ofLp j)))
              atTop (𝓝 (max 0 (-0))) :=
            (tendsto_const_nhds (x := (0 : ℝ))).max hminj.neg
          have h2 : Tendsto (fun k ↦ max 0 (-(xSeq k).ofLp j))
              atTop (𝓝 (max 0 (-xStar.ofLp j))) :=
            (tendsto_const_nhds (x := (0 : ℝ))).max hxj.neg
          have h2' : max 0 (-xStar.ofLp j) = 0 := max_eq_left (neg_nonpos.2 (hfeas'.nonneg j))
          simpa [h2'] using h1.add h2
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
          (fun k ↦ le_max_left 0 _) (fun k ↦ ?_)
        rcases le_total ((xSeq k).ofLp j) (-(zSeq k).ofLp j) with hle | hle
        · have hneg : (zSeq k).ofLp j ≤ -(xSeq k).ofLp j := by linarith
          exact le_add_of_nonneg_of_le (le_max_left 0 _) (max_le_max_left 0 hneg)
        · rw [min_eq_right hle, neg_neg]
          exact le_add_of_le_of_nonneg le_rfl (le_max_left 0 _)
      have hcomb := hstat.sub hz_pos_tend
      rw [sub_zero] at hcomb
      refine hcomb.congr fun k ↦ ?_
      have hc_diff : DifferentiableAt ℝ c (xSeq k) := hc.differentiable one_ne_zero (xSeq k)
      have hadj : (fderiv ℝ c (xSeq k)).adjoint (ySeq k) =
          -∑ i : Fin m, μSeq k i • ∇ ((stdConstrainedNLP f c).eqCon i) (xSeq k) := by
        rw [adjoint_fderiv_eq_sum_smul_gradient hc_diff (ySeq k), ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [heq_fn i]; simp [μSeq]
      have hz_split : zSeq k - WithLp.toLp 2 (fun j : Fin n ↦ max 0 ((zSeq k).ofLp j)) =
          -∑ j : Fin n, lamSeq k j • ∇ ((stdConstrainedNLP f c).ineqCon j) (xSeq k) := by
        ext j
        simp only [WithLp.ofLp_sub, WithLp.ofLp_neg, WithLp.ofLp_sum, WithLp.ofLp_smul,
          Pi.sub_apply, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hgrad_ineq,
          PiLp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
          ↓reduceIte, lamSeq]
        rcases le_total 0 ((zSeq k).ofLp j) with hz0 | hz0
        · rw [max_eq_right hz0, max_eq_left (neg_nonpos.2 hz0)]; ring
        · rw [max_eq_left hz0, max_eq_right (neg_nonneg.2 hz0)]; ring
      rw [stdConstrainedNLP_obj, hadj]
      calc ∇ f (xSeq k) +
              (-∑ i : Fin m, μSeq k i • ∇ ((stdConstrainedNLP f c).eqCon i) (xSeq k)) +
              zSeq k - WithLp.toLp 2 (fun j : Fin n ↦ max 0 ((zSeq k).ofLp j))
          = ∇ f (xSeq k) -
              (∑ i : Fin m, μSeq k i • ∇ ((stdConstrainedNLP f c).eqCon i) (xSeq k)) +
              (zSeq k - WithLp.toLp 2 (fun j : Fin n ↦ max 0 ((zSeq k).ofLp j))) := by abel
        _ = ∇ f (xSeq k) -
              (∑ i : Fin m, μSeq k i • ∇ ((stdConstrainedNLP f c).eqCon i) (xSeq k)) -
              (∑ j : Fin n, lamSeq k j • ∇ ((stdConstrainedNLP f c).ineqCon j) (xSeq k)) := by
            rw [hz_split]; abel
    · have hxj : Tendsto (fun k ↦ (xSeq k).ofLp j) atTop (𝓝 (xStar.ofLp j)) :=
        ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).continuousAt.tendsto.comp hx_tend
      have hminj : Tendsto (fun k ↦ min ((xSeq k).ofLp j) (-(zSeq k).ofLp j)) atTop (𝓝 0) := by
        have h0 :=
          ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).continuousAt.tendsto.comp hcomp
        rw [show (((fun p : Fin n → ℝ ↦ p j) ∘ WithLp.ofLp) 0) = 0 by simp] at h0
        exact h0.congr fun k ↦ by simp [vecMin_apply]
      have hmin0 : Tendsto (fun k ↦ min ((xSeq k).ofLp j) 0) atTop (𝓝 0) := by
        have h := hxj.min (tendsto_const_nhds (x := (0 : ℝ)))
        rwa [min_eq_right (hfeas'.nonneg j)] at h
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hminj (by simpa using hminj.max hmin0)
        (fun k ↦ min_le_min_left _ (le_max_right 0 _)) (fun k ↦ ?_)
      simp only [stdConstrainedNLP_ineqCon, lamSeq]
      rcases le_total 0 (-(zSeq k).ofLp j) with hle | hle
      · rw [max_eq_right hle]; exact le_max_left _ _
      · rw [max_eq_left hle]; exact le_max_right _ _
  · rintro ⟨xSeq, μSeq, lamSeq, hx_tend, _, hstat, hcomp⟩
    let ySeq : ℕ → EuclideanSpace ℝ (Fin m) := fun k ↦ WithLp.toLp 2 (fun i ↦ -μSeq k i)
    let zSeq : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ WithLp.toLp 2 (fun j ↦ -lamSeq k j)
    refine ⟨xSeq, zSeq, ySeq, hx_tend, ?_, ?_⟩
    · refine hstat.congr fun k ↦ ?_
      have hc_diff : DifferentiableAt ℝ c (xSeq k) := hc.differentiable one_ne_zero (xSeq k)
      have hadj : (fderiv ℝ c (xSeq k)).adjoint (ySeq k) =
          -∑ i : Fin m, μSeq k i • ∇ ((stdConstrainedNLP f c).eqCon i) (xSeq k) := by
        rw [adjoint_fderiv_eq_sum_smul_gradient hc_diff (ySeq k), ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [heq_fn i]; simp [ySeq]
      have hz_sum : zSeq k =
          -∑ j : Fin n, lamSeq k j • ∇ ((stdConstrainedNLP f c).ineqCon j) (xSeq k) := by
        ext j; simp [zSeq, hgrad_ineq, Pi.single_apply]
      rw [stdConstrainedNLP_obj] at hstat ⊢
      rw [hadj, hz_sum]; abel
    · rw [show (0 : EuclideanSpace ℝ (Fin n)) = WithLp.toLp 2 0 from rfl]
      refine (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).continuousAt.tendsto.comp
        (tendsto_pi_nhds.2 fun j ↦ ?_)
      simpa [zSeq, stdConstrainedNLP_ineqCon] using hcomp j

/-- Unqualified first-order necessity: every feasible local minimizer `xStar` of a $C^1$ program
$\min_x \{ f(x) \mid c(x) = 0,\ x \ge 0 \}$ is AKKT stationary without constraint qualifications.
-/
theorem isAKKTStationary_of_isLocalMinOn {xStar : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ 1 f) (hc : ContDiff ℝ 1 c) (hfeas : IsNLPFeasible c xStar)
    (hmin : IsLocalMinOn f {x | IsNLPFeasible c x} xStar) : IsAKKTStationary f c xStar := by
  refine (isAKKTStationary_iff_isAKKTPoint hc).2 ?_
  have hfeas_set : (stdConstrainedNLP f c).feasibleSet = {x | IsNLPFeasible c x} := by
    ext x; exact (isNLPFeasible_iff_stdConstrainedNLP f c x).symm
  refine Optimization.NonlinearProgram.isAKKTPoint_of_isLocalMinOn (stdConstrainedNLP f c)
    ((isNLPFeasible_iff_stdConstrainedNLP f c xStar).1 hfeas)
    (by simpa [stdConstrainedNLP_obj, hfeas_set] using hmin) hf.contDiffAt
    (fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp xStar hc.contDiffAt)
    (fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt)
end StationarityTheory

/-- Sharpness witness: there exist $C^\infty$ functions $f, c$ on `EuclideanSpace ℝ (Fin 1)`, a
sequence $x^k \to x^\ast$, and positive strictly decreasing tolerances $\varepsilon_k \searrow 0$
such that $x^\ast$ is a global minimizer of $f$ on the feasible set and each $x^k$ is
$\varepsilon_k$-KKT stationary, yet $x^\ast$ is not KKT stationary. -/
theorem exists_epsKKTStationary_tendsto_not_isKKTStationary :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ)
      (c : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (xSeq : ℕ → EuclideanSpace ℝ (Fin 1)) (εSeq : ℕ → ℝ) (xStar : EuclideanSpace ℝ (Fin 1)),
      ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ c ∧
      (∀ k, 0 < εSeq k) ∧ StrictAnti εSeq ∧ Tendsto εSeq atTop (𝓝 0) ∧
      IsNLPFeasible c xStar ∧ IsMinOn f {x | IsNLPFeasible c x} xStar ∧
      Tendsto xSeq atTop (𝓝 xStar) ∧ (∀ k, IsEpsKKTStationary f c (εSeq k) (xSeq k)) ∧
      ¬ IsKKTStationary f c xStar := by
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ -x.ofLp 0
  let c : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun x ↦ WithLp.toLp 2 (fun _ ↦ (x.ofLp 0) ^ 2)
  let t : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  let xSeq : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦ WithLp.toLp 2 (fun _ ↦ t k)
  let εSeq : ℕ → ℝ := fun k ↦ (t k) ^ 2
  let xStar : EuclideanSpace ℝ (Fin 1) := 0
  have hf_smooth : ContDiff ℝ ∞ f := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.neg
  have hc_smooth : ContDiff ℝ ∞ c :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.contDiff.comp
      (contDiff_pi.2 fun _ ↦ ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff).pow 2)
  have ht_pos : ∀ k, 0 < t k := fun k ↦ inv_pos.2 (by positivity)
  have ht_anti : StrictAnti t := fun _ _ hab ↦
    inv_strictAnti₀ (by positivity) (by gcongr)
  have ht_tendsto : Tendsto t atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hε_pos : ∀ k, 0 < εSeq k := fun k ↦ sq_pos_of_pos (ht_pos k)
  have hε_anti : StrictAnti εSeq := fun _ _ hab ↦
    (sq_lt_sq₀ (ht_pos _).le (ht_pos _).le).2 (ht_anti hab)
  have hfeas0 : IsNLPFeasible c xStar := ⟨fun _ ↦ le_rfl, by ext i; simp [c, xStar]⟩
  have hmin0 : IsMinOn f {x | IsNLPFeasible c x} xStar := fun x hx ↦ by
    have hx0 : (x.ofLp 0) ^ 2 = 0 := by
      simpa [c] using congr_arg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w.ofLp 0) hx.2
    simp [f, xStar, sq_eq_zero_iff.1 hx0]
  have hx_tendsto : Tendsto xSeq atTop (𝓝 xStar) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).continuousAt.tendsto.comp
      (tendsto_pi_nhds.2 fun _ ↦ ht_tendsto)
  have hgrad_f : ∀ x : EuclideanSpace ℝ (Fin 1), ∇ f x = -EuclideanSpace.single 0 (1 : ℝ) :=
    fun x ↦ HasGradientAt.gradient <| hasGradientAt_iff_hasFDerivAt.2 <| by
      simpa only [map_neg] using
        (hasGradientAt_iff_hasFDerivAt.1 (hasGradientAt_coord (0 : Fin 1) x)).fun_neg
  have hgrad_c0 : ∀ x : EuclideanSpace ℝ (Fin 1),
      ∇ (fun z : EuclideanSpace ℝ (Fin 1) ↦ (c z).ofLp 0) x =
        (2 * x.ofLp 0) • EuclideanSpace.single 0 (1 : ℝ) := fun x ↦ by
    have h1 := (hasGradientAt_iff_hasFDerivAt.1 (hasGradientAt_coord (0 : Fin 1) x)).pow 2
    refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.2 ?_)
    convert h1 using 1; ext v; simp only [map_smul, smul_apply, smul_eq_mul]; ring
  have heps_kkt : ∀ k, IsEpsKKTStationary f c (εSeq k) (xSeq k) := fun k ↦ by
    let yk : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (2 * t k)⁻¹)
    refine ⟨yk, 0, ?_, ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · have hc_diff : DifferentiableAt ℝ c (xSeq k) := (hc_smooth.differentiable (by simp)) (xSeq k)
      have hres : ∇ f (xSeq k) + (fderiv ℝ c (xSeq k)).adjoint yk + 0 = 0 := by
        rw [add_zero, hgrad_f, adjoint_fderiv_eq_sum_smul_gradient hc_diff yk,
          Fin.sum_univ_one, hgrad_c0]
        ext i; fin_cases i; have htk_ne : t k ≠ 0 := (ht_pos k).ne'
        simp only [WithLp.ofLp_add, WithLp.ofLp_neg, WithLp.ofLp_smul, Pi.add_apply, Pi.neg_apply,
          Pi.smul_apply, smul_eq_mul, yk, xSeq]
        change -(1 : ℝ) + (2 * t k)⁻¹ * ((2 * t k) * 1) = 0; field_simp [htk_ne]; ring
      rw [hres, norm_zero]; exact (hε_pos k).le
    · have hnorm_sq : ‖c (xSeq k)‖ ^ 2 = (εSeq k) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]; simp [c, xSeq, εSeq]
      exact (by nlinarith [norm_nonneg (c (xSeq k)), hε_pos k, hnorm_sq] : ‖c (xSeq k)‖ ≤ εSeq k)
    · fin_cases i; exact (neg_nonpos.2 (hε_pos k).le).trans (ht_pos k).le
    · fin_cases i; exact (hε_pos k).le
    · fin_cases i; simp [xSeq, min_eq_right (ht_pos k).le, (hε_pos k).le]
  have hnot_kkt : ¬ IsKKTStationary f c xStar := by
    rw [isKKTStationary_iff]; rintro ⟨_, y, z, hz, _, hstat⟩
    have hc_diff0 : DifferentiableAt ℝ c xStar := (hc_smooth.differentiable (by simp)) xStar
    rw [hgrad_f, adjoint_fderiv_eq_sum_smul_gradient hc_diff0 y, Fin.sum_univ_one, hgrad_c0]
      at hstat
    linarith [hz 0, show -(1 : ℝ) + z.ofLp 0 = 0 by
      simpa [xStar] using congr_arg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w.ofLp 0) hstat]
  exact ⟨f, c, xSeq, εSeq, xStar, hf_smooth, hc_smooth, hε_pos, hε_anti,
    by simpa [εSeq] using ht_tendsto.pow 2, hfeas0, hmin0, hx_tendsto, heps_kkt, hnot_kkt⟩

end Papers.arxiv_2210_15825
