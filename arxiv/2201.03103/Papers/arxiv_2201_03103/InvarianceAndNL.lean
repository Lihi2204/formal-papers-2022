module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulia De Pasquale, Kevin D. Smith,
   Francesco Bullo, Maria Elena Valcher, "Dual Seminorms, Ergodic Coefficients and
   Semicontraction Theory", arXiv:2201.03103 (v3), https://arxiv.org/abs/2201.03103. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Real.DiniDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.arxiv_2201_03103.SeminormCore

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Subspace Invariance and Nonlinear Discrete/Continuous-Time Semicontraction

Formalization of Section V (, `arXiv:2201.03103v3`):
, , ,
, , CT semicontractivity
(`main.tex:1842–1846`), , and the CT conservation theorem
(`main.tex:1953–1979`).
-/

public section

open ENNReal Filter MeasureTheory Matrix Set Submodule Topology
open scoped Matrix InnerProductSpace Interval

namespace Papers.arxiv_2201_03103

/-! ### 1. Orthogonal/parallel projections, `OrthSpace` maps, and Jacobian matrices -/

section ProjectionsAndJacobians
variable {n : ℕ}

/-- Perpendicular component $x_\perp = \Pi_\perp x$ onto $\mathcal{K}^\perp$. -/
noncomputable def perpProj (K : Submodule ℝ (Fin n → ℝ)) (x : Fin n → ℝ) : Fin n → ℝ :=
  orthProjMatrix K *ᵥ x
theorem perpProj_def (K : Submodule ℝ (Fin n → ℝ)) (x : Fin n → ℝ) :
    perpProj K x = orthProjMatrix K *ᵥ x := by rfl

/-- Parallel component $x_\parallel = (I_n - \Pi_\perp) x$ in $\mathcal{K}$. -/
noncomputable def parProj (K : Submodule ℝ (Fin n → ℝ)) (x : Fin n → ℝ) : Fin n → ℝ :=
  (1 - orthProjMatrix K) *ᵥ x
theorem parProj_def (K : Submodule ℝ (Fin n → ℝ)) (x : Fin n → ℝ) :
    parProj K x = (1 - orthProjMatrix K) *ᵥ x := by rfl

/-- Perpendicular vector field $f_\perp(x) = \Pi_\perp f(x)$. -/
noncomputable def perpField (K : Submodule ℝ (Fin n → ℝ))
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) : Fin n → ℝ := orthProjMatrix K *ᵥ f x
theorem perpField_def (K : Submodule ℝ (Fin n → ℝ))
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    perpField K f x = orthProjMatrix K *ᵥ f x := by rfl

/-- Parallel vector field $f_\parallel(x) = (I_n - \Pi_\perp) f(x)$. -/
noncomputable def parField (K : Submodule ℝ (Fin n → ℝ))
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) : Fin n → ℝ :=
  (1 - orthProjMatrix K) *ᵥ f x
theorem parField_def (K : Submodule ℝ (Fin n → ℝ))
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    parField K f x = (1 - orthProjMatrix K) *ᵥ f x := by rfl

/-- Perpendicular vector field restricted as an endomap of `OrthSpace s`. -/
noncomputable def perpFieldOrth (s : Seminorm ℝ (Fin n → ℝ))
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (y : OrthSpace s) : OrthSpace s :=
  ⟨orthProjMatrix (seminormKernel s) *ᵥ f y.val, orthProjMatrix_mulVec_mem_orthComplement _ _⟩
@[simp] theorem val_perpFieldOrth (s : Seminorm ℝ (Fin n → ℝ))
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (y : OrthSpace s) :
    (perpFieldOrth s f y).val = perpField (seminormKernel s) f y.val := by rfl

/-- Canonical projection of $x \in \mathbb{R}^n$ into `OrthSpace s`. -/
noncomputable def toOrthSpace (s : Seminorm ℝ (Fin n → ℝ)) (x : Fin n → ℝ) : OrthSpace s :=
  ⟨orthProjMatrix (seminormKernel s) *ᵥ x, orthProjMatrix_mulVec_mem_orthComplement _ _⟩
@[simp] theorem val_toOrthSpace (s : Seminorm ℝ (Fin n → ℝ)) (x : Fin n → ℝ) :
    (toOrthSpace s x).val = perpProj (seminormKernel s) x := by rfl

theorem norm_toOrthSpace (s : Seminorm ℝ (Fin n → ℝ)) (x : Fin n → ℝ) :
    ‖toOrthSpace s x‖ = s x := by
  rw [norm_orthSpace_eq, val_toOrthSpace, perpProj_def, seminorm_orthProjMatrix_mulVec]
theorem toOrthSpace_sub (s : Seminorm ℝ (Fin n → ℝ)) (x y : Fin n → ℝ) :
    toOrthSpace s (x - y) = toOrthSpace s x - toOrthSpace s y :=
  OrthSpace.ext (by simp [perpProj_def, mulVec_sub])

/-- Jacobian matrix of $g : \mathbb{R}^n \to \mathbb{R}^n$ at $x$, extracted from `fderiv`. -/
noncomputable def jacobianMatrix (g : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix' (fderiv ℝ g x).toLinearMap
theorem jacobianMatrix_def (g : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    jacobianMatrix g x = LinearMap.toMatrix' (fderiv ℝ g x).toLinearMap := by rfl
theorem jacobianMatrix_mulVec (g : (Fin n → ℝ) → (Fin n → ℝ)) (x v : Fin n → ℝ) :
    jacobianMatrix g x *ᵥ v = fderiv ℝ g x v := by
  rw [jacobianMatrix_def, ← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']; rfl
theorem jacobianMatrix_eq_of_hasFDerivAt {g : (Fin n → ℝ) → (Fin n → ℝ)}
    {A : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (hg : HasFDerivAt g (Matrix.toLin' A).toContinuousLinearMap x) : jacobianMatrix g x = A := by
  rw [jacobianMatrix_def, hg.fderiv]; exact LinearMap.toMatrix'_toLin' A
theorem parProj_eq_sub (K : Submodule ℝ (Fin n → ℝ)) (x : Fin n → ℝ) :
    parProj K x = x - perpProj K x := by rw [parProj_def, perpProj_def, sub_mulVec, one_mulVec]
theorem parProj_add_perpProj (K : Submodule ℝ (Fin n → ℝ)) (x : Fin n → ℝ) :
    parProj K x + perpProj K x = x := by rw [parProj_eq_sub, sub_add_cancel]
theorem parProj_mem (K : Submodule ℝ (Fin n → ℝ)) (x : Fin n → ℝ) : parProj K x ∈ K := by
  rw [parProj_eq_sub, perpProj_def]; exact sub_orthProjMatrix_mulVec_mem K x
theorem perpProj_mem_orthComplement (K : Submodule ℝ (Fin n → ℝ)) (x : Fin n → ℝ) :
    perpProj K x ∈ orthComplement K := orthProjMatrix_mulVec_mem_orthComplement K x
theorem parProj_eq_zero_iff (K : Submodule ℝ (Fin n → ℝ)) (x : Fin n → ℝ) :
    parProj K x = 0 ↔ x ∈ orthComplement K := by
  rw [parProj_eq_sub, perpProj_def, sub_eq_zero, eq_comm, orthProjMatrix_mulVec_eq_self_iff]
theorem perpProj_eq_zero_iff (K : Submodule ℝ (Fin n → ℝ)) (x : Fin n → ℝ) :
    perpProj K x = 0 ↔ x ∈ K := orthProjMatrix_mulVec_eq_zero_iff K x

end ProjectionsAndJacobians

section OrthSpaceCalculus
variable {n : ℕ}

local instance instFiniteDimensionalOrthSpace (s : Seminorm ℝ (Fin n → ℝ)) :
    FiniteDimensional ℝ (OrthSpace s) :=
  Module.Finite.of_injective
    ({ toFun := OrthSpace.val, map_add' := fun _ _ ↦ rfl,
       map_smul' := fun _ _ ↦ rfl } : OrthSpace s →ₗ[ℝ] Fin n → ℝ)
    fun _ _ h ↦ OrthSpace.ext h
private noncomputable def orthSpaceValCLM (s : Seminorm ℝ (Fin n → ℝ)) :
    OrthSpace s →L[ℝ] (Fin n → ℝ) := LinearMap.toContinuousLinearMap
  { toFun := OrthSpace.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
private noncomputable def toOrthSpaceCLM (s : Seminorm ℝ (Fin n → ℝ)) :
    (Fin n → ℝ) →L[ℝ] OrthSpace s := LinearMap.mkContinuous
  { toFun := toOrthSpace s, map_add' := fun _ _ ↦ OrthSpace.ext (by simp [perpProj_def, mulVec_add])
    map_smul' := fun _ _ ↦ OrthSpace.ext (by simp [perpProj_def, mulVec_smul]) }
  (∑ i : Fin n, s (Pi.single i 1)) fun x ↦ by
    change ‖toOrthSpace s x‖ ≤ _; rw [norm_toOrthSpace]; exact seminorm_le_const_mul_norm s x
private lemma toOrthSpaceCLM_apply (s : Seminorm ℝ (Fin n → ℝ)) (x : Fin n → ℝ) :
    toOrthSpaceCLM s x = toOrthSpace s x := rfl
private lemma comp_toLin_comp_orthSpaceValCLM (s : Seminorm ℝ (Fin n → ℝ))
    (A : Matrix (Fin n) (Fin n) ℝ) :
    (toOrthSpaceCLM s).comp ((Matrix.toLin' A).toContinuousLinearMap.comp (orthSpaceValCLM s)) =
      projRestrictCLM s A := by
  ext1 y; apply OrthSpace.ext
  change (toOrthSpace s ((Matrix.toLin' A) y.val)).val = (projRestrictCLM s A y).val
  rw [val_toOrthSpace, perpProj_def, Matrix.toLin'_apply, projRestrictCLM_apply]
private lemma hasFDerivAt_jacobianMatrix {g : (Fin n → ℝ) → (Fin n → ℝ)} {x : Fin n → ℝ}
    (hg : DifferentiableAt ℝ g x) :
    HasFDerivAt g (Matrix.toLin' (jacobianMatrix g x)).toContinuousLinearMap x := by
  rw [show (Matrix.toLin' (jacobianMatrix g x)).toContinuousLinearMap = fderiv ℝ g x from
    ContinuousLinearMap.ext fun v ↦ jacobianMatrix_mulVec g x v]
  exact hg.hasFDerivAt
private lemma hasFDerivAt_perpFieldOrth {s : Seminorm ℝ (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {y : OrthSpace s} (hf : DifferentiableAt ℝ f y.val) :
    HasFDerivAt (perpFieldOrth s f) (projRestrictCLM s (jacobianMatrix f y.val)) y :=
  comp_toLin_comp_orthSpaceValCLM s _ ▸ (toOrthSpaceCLM s).hasFDerivAt.comp y
    ((hasFDerivAt_jacobianMatrix hf).comp y (orthSpaceValCLM s).hasFDerivAt)
private lemma hasFDerivAt_perpFieldOrth_shift {s : Seminorm ℝ (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} (x_par : Fin n → ℝ) {y : OrthSpace s}
    (hf : DifferentiableAt ℝ f (x_par + y.val)) :
    HasFDerivAt (perpFieldOrth s (fun z ↦ f (x_par + z)))
      (projRestrictCLM s (jacobianMatrix f (x_par + y.val))) y := by
  have h1 := (hasFDerivAt_jacobianMatrix hf).comp y.val ((hasFDerivAt_id y.val).const_add x_par)
  rw [ContinuousLinearMap.comp_id] at h1
  exact comp_toLin_comp_orthSpaceValCLM s _ ▸ (toOrthSpaceCLM s).hasFDerivAt.comp y
    (h1.comp y (orthSpaceValCLM s).hasFDerivAt)
private lemma continuous_jacobianMatrix_of_continuous_fderiv {g : (Fin n → ℝ) → (Fin n → ℝ)}
    {C : Set (Fin n → ℝ)} (hc : ContinuousOn (fderiv ℝ g) C) :
    ContinuousOn (jacobianMatrix g) C := by
  rw [continuousOn_iff_continuous_domRestrict]; refine continuous_matrix fun i j ↦ ?_
  have happly : Continuous fun x : C ↦ (C.domRestrict (fderiv ℝ g) x) (Pi.single j (1 : ℝ)) :=
    (continuousOn_iff_continuous_domRestrict.mp hc).clm_apply continuous_const
  exact ((continuous_apply i).comp happly).congr fun x ↦ by
    change ((fderiv ℝ g x.1) (Pi.single j (1 : ℝ))) i = jacobianMatrix g x.1 i j
    rw [jacobianMatrix_def, LinearMap.toMatrix'_apply]; rfl

/-! ### 2. Subspace invariance (`def:invariance` and `lem:invariance`) -/

section SubspaceInvariance

/-- Definition (, `main.tex:1326–1328`): $V$ is *$f$-invariant* on $C$
if $f(x + v) - f(x) \in V$ for all $x \in C$ and $v \in V$. -/
def IsSubspaceInvariantOn (f : (Fin n → ℝ) → (Fin n → ℝ))
    (V : Submodule ℝ (Fin n → ℝ)) (C : Set (Fin n → ℝ)) : Prop :=
  ∀ x ∈ C, ∀ v ∈ V, f (x + v) - f x ∈ V
theorem isSubspaceInvariantOn_iff (f : (Fin n → ℝ) → (Fin n → ℝ))
    (V : Submodule ℝ (Fin n → ℝ)) (C : Set (Fin n → ℝ)) :
    IsSubspaceInvariantOn f V C ↔ ∀ x ∈ C, ∀ v ∈ V, f (x + v) - f x ∈ V := by rfl

/-- Repaired differential characterization (, `main.tex:1330–1354`):
when `C` is `V`-translation-invariant (`∀ x ∈ C, ∀ v ∈ V, x + v ∈ C`), every $V$-line through
$x \in C$ stays in $C$ (convex along $V$-cosets), giving
`IsSubspaceInvariantOn f V C ↔ ∀ x ∈ C, ∀ v ∈ V, Df x *ᵥ v ∈ V`. -/
theorem isSubspaceInvariantOn_iff_fderiv
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {Df : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {V : Submodule ℝ (Fin n → ℝ)} {C : Set (Fin n → ℝ)}
    (hC_inv : ∀ x ∈ C, ∀ v ∈ V, x + v ∈ C)
    (hf : ∀ x ∈ C, HasFDerivAt f (Matrix.toLin' (Df x)).toContinuousLinearMap x) :
    IsSubspaceInvariantOn f V C ↔ ∀ x ∈ C, ∀ v ∈ V, Df x *ᵥ v ∈ V := by
  let P := (Matrix.mulVecLin (orthProjMatrix V)).toContinuousLinearMap
  have hP : ∀ w : Fin n → ℝ, P w = orthProjMatrix V *ᵥ w := fun _ ↦ rfl
  refine ⟨fun hinv x hx v hv ↦ ?_, fun hDf x hx v hv ↦ ?_⟩
  · have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hPcomp := P.hasFDerivAt.comp_hasDerivAt 0
      ((hf x hx).comp_hasDerivAt_of_eq 0 hline (by simp))
    change HasDerivAt (fun t : ℝ ↦ P (f (x + t • v))) (P (Df x *ᵥ v)) 0 at hPcomp
    have hconst : (fun t : ℝ ↦ P (f (x + t • v))) = fun _ ↦ P (f x) := funext fun t ↦ by
      have hzero : P (f (x + t • v) - f x) = 0 :=
        (orthProjMatrix_mulVec_eq_zero_iff V _).mpr (hinv x hx (t • v) (V.smul_mem t hv))
      rw [map_sub, sub_eq_zero] at hzero; exact hzero
    rw [← orthProjMatrix_mulVec_eq_zero_iff, ← hP]
    exact hPcomp.unique (hconst ▸ hasDerivAt_const 0 (P (f x)))
  · let g : ℝ → Fin n → ℝ := fun t ↦ P (f (x + t • v))
    have hg_deriv : ∀ t : ℝ, HasDerivAt g 0 t := fun t ↦ by
      have hxt : x + t • v ∈ C := hC_inv x hx (t • v) (V.smul_mem t hv)
      have hline : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
        simpa using ((hasDerivAt_id t).smul_const v).const_add x
      have hPcomp := P.hasFDerivAt.comp_hasDerivAt t ((hf (x + t • v) hxt).comp_hasDerivAt t hline)
      change HasDerivAt g (P (Df (x + t • v) *ᵥ v)) t at hPcomp; rw [hP] at hPcomp
      rwa [(orthProjMatrix_mulVec_eq_zero_iff V _).mpr (hDf (x + t • v) hxt v hv)] at hPcomp
    have h10 : g 1 = g 0 := is_const_of_deriv_eq_zero
      (fun t ↦ (hg_deriv t).differentiableAt) (fun t ↦ (hg_deriv t).deriv) 1 0
    rw [← orthProjMatrix_mulVec_eq_zero_iff, ← hP, map_sub, sub_eq_zero]; simpa [g] using h10

/-- Specialization of `isSubspaceInvariantOn_iff_fderiv` to `C = Set.univ`. -/
theorem isSubspaceInvariantOn_univ_iff_fderiv
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {Df : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {V : Submodule ℝ (Fin n → ℝ)}
    (hf : ∀ x : Fin n → ℝ, HasFDerivAt f (Matrix.toLin' (Df x)).toContinuousLinearMap x) :
    IsSubspaceInvariantOn f V Set.univ ↔ ∀ x : Fin n → ℝ, ∀ v ∈ V, Df x *ᵥ v ∈ V :=
  (isSubspaceInvariantOn_iff_fderiv (fun _ _ _ _ ↦ Set.mem_univ _) (fun x _ ↦ hf x)).trans
    (by simp)

/-- Specialization of `isSubspaceInvariantOn_iff_fderiv` for `ContDiffOn ℝ 1 f Set.univ`. -/
theorem isSubspaceInvariantOn_univ_iff_contDiffOn
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {V : Submodule ℝ (Fin n → ℝ)}
    (hf : ContDiffOn ℝ 1 f Set.univ) :
    IsSubspaceInvariantOn f V Set.univ ↔
      ∀ x : Fin n → ℝ, ∀ v ∈ V, jacobianMatrix f x *ᵥ v ∈ V :=
  isSubspaceInvariantOn_univ_iff_fderiv fun x ↦
    hasFDerivAt_jacobianMatrix ((contDiffOn_univ.mp hf).differentiable one_ne_zero x)

/-- Counterexample showing why `V`-translation invariance is required in :
`f` is locally constant on `C = {x | x 0 < 1 ∨ 2 < x 0}`, so `Df ≡ 0` maps `V = ℝ ∙ ![1, 0]` into
`V`, yet invariance fails at `x = 0 ∈ C`, `v = ![3, 0] ∈ V` with `x + v ∈ C`. -/
theorem exists_not_lem_invariance_without_domain_invariant :
    ∃ (f : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (Df : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
      (V : Submodule ℝ (Fin 2 → ℝ)) (C : Set (Fin 2 → ℝ)),
      C.Nonempty ∧ IsOpen C ∧ ContDiffOn ℝ 1 f C ∧ ContinuousOn Df C ∧
      (∀ x ∈ C, HasFDerivAt f (Matrix.toLin' (Df x)).toContinuousLinearMap x) ∧
      (∀ x ∈ C, ∀ v ∈ V, Df x *ᵥ v ∈ V) ∧
      (∃ x ∈ C, ∃ v ∈ V, x + v ∈ C ∧ f (x + v) - f x ∉ V) ∧
      ¬ IsSubspaceInvariantOn f V C := by
  let f : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ if x 0 < 3 / 2 then 0 else ![0, 1]
  let Df : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 0
  let V : Submodule ℝ (Fin 2 → ℝ) := Submodule.span ℝ {![(1 : ℝ), 0]}
  let C : Set (Fin 2 → ℝ) := {x : Fin 2 → ℝ | x 0 < 1 ∨ 2 < x 0}
  have hU1 : IsOpen {y : Fin 2 → ℝ | y 0 < (1 : ℝ)} :=
    isOpen_lt (continuous_apply 0) continuous_const
  have hU2 : IsOpen {y : Fin 2 → ℝ | (2 : ℝ) < y 0} :=
    isOpen_lt continuous_const (continuous_apply 0)
  have hEq1 : ∀ x : Fin 2 → ℝ, x 0 < 1 → f =ᶠ[𝓝 x] fun _ ↦ (0 : Fin 2 → ℝ) := fun x hx ↦
    Filter.eventuallyEq_of_mem (hU1.mem_nhds hx) fun y (hy : y 0 < 1) ↦
      ite_eq_left_iff.mpr fun h ↦ absurd (by linarith) h
  have hEq2 : ∀ x : Fin 2 → ℝ, 2 < x 0 → f =ᶠ[𝓝 x] fun _ ↦ ![(0 : ℝ), 1] := fun x hx ↦
    Filter.eventuallyEq_of_mem (hU2.mem_nhds hx) fun y (hy : 2 < y 0) ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith)
  have hf_fderiv : ∀ x ∈ C, HasFDerivAt f (Matrix.toLin' (Df x)).toContinuousLinearMap x :=
    fun x hx ↦
    (by ext1 v; simp [Df] : (Matrix.toLin' (Df x)).toContinuousLinearMap = 0) ▸ hx.elim
      (fun h ↦ (hasFDerivAt_const (0 : Fin 2 → ℝ) x).congr_of_eventuallyEq (hEq1 x h))
      (fun h ↦ (hasFDerivAt_const ![(0 : ℝ), 1] x).congr_of_eventuallyEq (hEq2 x h))
  have hf_cd : ContDiffOn ℝ 1 f C := fun x hx ↦ hx.elim
    (fun h ↦ ((contDiffAt_const (c :=
      (0 : Fin 2 → ℝ))).congr_of_eventuallyEq (hEq1 x h)).contDiffWithinAt)
    (fun h ↦ ((contDiffAt_const (c :=
      ![(0 : ℝ), 1])).congr_of_eventuallyEq (hEq2 x h)).contDiffWithinAt)
  have hnot_mem : ![(0 : ℝ), 1] ∉ V := fun hm ↦ by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm; simpa using congrFun hc 1
  have hv_mem : ![(3 : ℝ), 0] ∈ V :=
    Submodule.mem_span_singleton.mpr ⟨3, by ext i; fin_cases i <;> norm_num⟩
  have hdiff_not : f ((0 : Fin 2 → ℝ) + ![3, 0]) - f 0 ∉ V := by
    dsimp only [f]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by norm_num)),
      ite_eq_left_iff.mpr (fun h ↦ absurd (by norm_num) h), sub_zero]; exact hnot_mem
  refine ⟨f, Df, V, C, ⟨0, Or.inl (by norm_num)⟩, hU1.union hU2, hf_cd, continuousOn_const,
    hf_fderiv, fun _ _ _ _ ↦ by simp [Df],
    ⟨0, Or.inl (by norm_num), ![3, 0], hv_mem, Or.inr (by norm_num), hdiff_not⟩,
    fun hinv ↦ hdiff_not (hinv 0 (Or.inl (by norm_num)) ![3, 0] hv_mem)⟩

end SubspaceInvariance

/-! ### 3. Discrete-time flows and strong semicontractivity (`def:semicontracting_dt`) -/

section DiscreteTimeDefs

/-- Time-varying $m$-step discrete-time flow $f^m(k_0, x) = f(k_0 + m - 1, \dots f(k_0, x))$. -/
def dtFlow (f : ℕ → (Fin n → ℝ) → (Fin n → ℝ)) (k₀ : ℕ) : ℕ → (Fin n → ℝ) → (Fin n → ℝ)
  | 0, x => x
  | m + 1, x => f (k₀ + m) (dtFlow f k₀ m x)
@[simp] theorem dtFlow_zero (f : ℕ → (Fin n → ℝ) → (Fin n → ℝ)) (k₀ : ℕ) (x : Fin n → ℝ) :
    dtFlow f k₀ 0 x = x := by rfl
theorem dtFlow_succ (f : ℕ → (Fin n → ℝ) → (Fin n → ℝ)) (k₀ m : ℕ) (x : Fin n → ℝ) :
    dtFlow f k₀ (m + 1) x = f (k₀ + m) (dtFlow f k₀ m x) := by rfl
@[simp] theorem dtFlow_one (f : ℕ → (Fin n → ℝ) → (Fin n → ℝ)) (k₀ : ℕ) (x : Fin n → ℝ) :
    dtFlow f k₀ 1 x = f k₀ x := by rw [dtFlow_succ, dtFlow_zero, add_zero]
theorem dtFlow_two (f : ℕ → (Fin n → ℝ) → (Fin n → ℝ)) (k₀ : ℕ) (x : Fin n → ℝ) :
    dtFlow f k₀ 2 x = f (k₀ + 1) (f k₀ x) := by rw [dtFlow_succ, dtFlow_one]

theorem dtFlow_add (f : ℕ → (Fin n → ℝ) → (Fin n → ℝ)) (k₀ a b : ℕ) (x : Fin n → ℝ) :
    dtFlow f k₀ (a + b) x = dtFlow f (k₀ + a) b (dtFlow f k₀ a x) := by
  induction b with | zero => simp | succ b ih => rw [← add_assoc, dtFlow_succ, dtFlow_succ, ih,
    add_assoc]

theorem differentiable_dtFlow {f : ℕ → (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : ∀ k : ℕ, Differentiable ℝ (f k)) (k₀ m : ℕ) : Differentiable ℝ (dtFlow f k₀ m) := by
  induction m with | zero => exact differentiable_id | succ m ih => exact (hf (k₀ + m)).comp ih

/-- Discrete-time trajectory predicate $x(k + 1) = f(k, x(k))$ (`\eqref{eq:dtsys}`). -/
def IsDTSystemTrajectory (f : ℕ → (Fin n → ℝ) → (Fin n → ℝ)) (x : ℕ → Fin n → ℝ) : Prop :=
  ∀ k : ℕ, x (k + 1) = f k (x k)
theorem isDTSystemTrajectory_iff (f : ℕ → (Fin n → ℝ) → (Fin n → ℝ)) (x : ℕ → Fin n → ℝ) :
    IsDTSystemTrajectory f x ↔ ∀ k : ℕ, x (k + 1) = f k (x k) := by rfl

theorem IsDTSystemTrajectory.dtFlow_eq {f : ℕ → (Fin n → ℝ) → (Fin n → ℝ)}
    {x : ℕ → Fin n → ℝ} (hx : IsDTSystemTrajectory f x) (k₀ m : ℕ) :
    dtFlow f k₀ m (x k₀) = x (k₀ + m) := by
  induction m with | zero => simp | succ m ih => rw [dtFlow_succ, ih, ← add_assoc, hx (k₀ + m)]

/-- Definition (, `main.tex:1389–1400`): $f$ is *strongly
semicontracting* on $C$ in $m \ge 1$ steps with factor $\rho \in [0, 1)$ (rate $\sqrt[m]{\rho}$) if
$\seminorm{D(f^m(k, x))} \le \rho$ for all $k \ge 0$ and $x \in C$. -/
def IsStronglySemicontractingDT (s : Seminorm ℝ (Fin n → ℝ))
    (f : ℕ → (Fin n → ℝ) → (Fin n → ℝ)) (C : Set (Fin n → ℝ)) (m : ℕ) (ρ : ℝ) : Prop :=
  1 ≤ m ∧ 0 ≤ ρ ∧ ρ < 1 ∧
    (∀ k : ℕ, ∀ x ∈ C, DifferentiableAt ℝ (dtFlow f k m) x) ∧
    (∀ k : ℕ, ∀ x ∈ C, inducedSeminorm s (jacobianMatrix (dtFlow f k m) x) ≤ ρ)
theorem isStronglySemicontractingDT_iff (s : Seminorm ℝ (Fin n → ℝ))
    (f : ℕ → (Fin n → ℝ) → (Fin n → ℝ)) (C : Set (Fin n → ℝ)) (m : ℕ) (ρ : ℝ) :
    IsStronglySemicontractingDT s f C m ρ ↔
      1 ≤ m ∧ 0 ≤ ρ ∧ ρ < 1 ∧ (∀ k : ℕ, ∀ x ∈ C, DifferentiableAt ℝ (dtFlow f k m) x) ∧
        (∀ k : ℕ, ∀ x ∈ C, inducedSeminorm s (jacobianMatrix (dtFlow f k m) x) ≤ ρ) := by rfl

/-- One-step ($m = 1$) strong discrete-time semicontractivity. -/
def IsStronglyOneStepSemicontractingDT (s : Seminorm ℝ (Fin n → ℝ))
    (f : ℕ → (Fin n → ℝ) → (Fin n → ℝ)) (C : Set (Fin n → ℝ)) (ρ : ℝ) : Prop :=
  IsStronglySemicontractingDT s f C 1 ρ
theorem isStronglyOneStepSemicontractingDT_iff (s : Seminorm ℝ (Fin n → ℝ))
    (f : ℕ → (Fin n → ℝ) → (Fin n → ℝ)) (C : Set (Fin n → ℝ)) (ρ : ℝ) :
    IsStronglyOneStepSemicontractingDT s f C ρ ↔
      0 ≤ ρ ∧ ρ < 1 ∧ (∀ k : ℕ, ∀ x ∈ C, DifferentiableAt ℝ (f k) x) ∧
        (∀ k : ℕ, ∀ x ∈ C, inducedSeminorm s (jacobianMatrix (f k) x) ≤ ρ) := by
  have hflow : ∀ k : ℕ, dtFlow f k 1 = f k := fun k ↦ funext (dtFlow_one f k)
  simp [IsStronglyOneStepSemicontractingDT, IsStronglySemicontractingDT, hflow]

theorem isStronglySemicontractingDT_of_hasFDerivAt {s : Seminorm ℝ (Fin n → ℝ)}
    {f : ℕ → (Fin n → ℝ) → (Fin n → ℝ)} {Df_m : ℕ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {C : Set (Fin n → ℝ)} {m : ℕ} {ρ : ℝ} (hm : 1 ≤ m) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hf : ∀ k : ℕ, ∀ x ∈ C,
      HasFDerivAt (dtFlow f k m) (Matrix.toLin' (Df_m k x)).toContinuousLinearMap x)
    (hbound : ∀ k : ℕ, ∀ x ∈ C, inducedSeminorm s (Df_m k x) ≤ ρ) :
    IsStronglySemicontractingDT s f C m ρ :=
  ⟨hm, hρ0, hρ1, fun k x hx ↦ (hf k x hx).differentiableAt, fun k x hx ↦ by
    rw [jacobianMatrix_eq_of_hasFDerivAt (hf k x hx)]; exact hbound k x hx⟩

end DiscreteTimeDefs

/-! ### 4. Discrete-time invariance theorem (`mythe:contrperpdy`) and $m = 2$ witness -/

section DiscreteTimeInvariance

theorem isSubspaceInvariantOn_dtFlow {f : ℕ → (Fin n → ℝ) → (Fin n → ℝ)}
    {V : Submodule ℝ (Fin n → ℝ)}
    (hinv : ∀ k : ℕ, IsSubspaceInvariantOn (f k) V Set.univ) (k₀ m : ℕ) :
    IsSubspaceInvariantOn (dtFlow f k₀ m) V Set.univ := by
  induction m with
  | zero => exact fun _ _ _ hv ↦ by simpa using hv
  | succ m ih =>
      intro x _ v hv
      have hmem := ih x trivial v hv
      rw [dtFlow_succ, dtFlow_succ, show dtFlow f k₀ m (x + v) =
        dtFlow f k₀ m x + (dtFlow f k₀ m (x + v) - dtFlow f k₀ m x) by abel]
      exact hinv (k₀ + m) (dtFlow f k₀ m x) trivial _ hmem

/-- Part (i) of Theorem : cascade decomposition when `seminormKernel s`
is `f`-invariant. -/
theorem dt_invariance_cascade {s : Seminorm ℝ (Fin n → ℝ)}
    {f : ℕ → (Fin n → ℝ) → (Fin n → ℝ)}
    (hinv : ∀ k : ℕ, IsSubspaceInvariantOn (f k) (seminormKernel s) Set.univ)
    {x : ℕ → Fin n → ℝ} (hx : IsDTSystemTrajectory f x) (k : ℕ) :
    parProj (seminormKernel s) (x (k + 1)) =
        parField (seminormKernel s) (f k)
          (parProj (seminormKernel s) (x k) + perpProj (seminormKernel s) (x k)) ∧
      perpProj (seminormKernel s) (x (k + 1)) =
        perpField (seminormKernel s) (f k) (perpProj (seminormKernel s) (x k)) := by
  let K := seminormKernel s
  refine ⟨by rw [hx k, parProj_def, parField_def, parProj_add_perpProj], ?_⟩
  have hzero : orthProjMatrix K *ᵥ (f k (x k) - f k (perpProj K (x k))) = 0 := by
    rw [orthProjMatrix_mulVec_eq_zero_iff]
    simpa only [add_comm, parProj_add_perpProj] using
      hinv k (perpProj K (x k)) trivial (parProj K (x k)) (parProj_mem K (x k))
  rw [mulVec_sub, sub_eq_zero] at hzero; rw [hx k, perpProj_def, perpField_def, hzero]

private lemma perpFieldOrth_contraction_of_hasFDerivAt {s : Seminorm ℝ (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin n → ℝ)} {J : OrthSpace s → Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ}
    (hdiff : ∀ y : OrthSpace s, HasFDerivAt (perpFieldOrth s g) (projRestrictCLM s (J y)) y)
    (hbound : ∀ y : OrthSpace s, inducedSeminorm s (J y) ≤ ρ) :
    (∀ y : OrthSpace s,
      DifferentiableAt ℝ (perpFieldOrth s g) y ∧ ‖fderiv ℝ (perpFieldOrth s g) y‖ ≤ ρ) ∧
      (∀ x y : OrthSpace s, ‖perpFieldOrth s g x - perpFieldOrth s g y‖ ≤ ρ * ‖x - y‖) := by
  have hnorm : ∀ y : OrthSpace s, ‖fderiv ℝ (perpFieldOrth s g) y‖ ≤ ρ := fun y ↦ by
    rw [(hdiff y).fderiv, ← inducedSeminorm_eq_opNorm]; exact hbound y
  exact ⟨fun y ↦ ⟨(hdiff y).differentiableAt, hnorm y⟩,
    fun _ _ ↦ convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ (hdiff z).differentiableAt) (fun z _ ↦ hnorm z) trivial trivial⟩

/-- Part (ii) of Theorem  (`m = 1`): perpendicular dynamics on
`OrthSpace s` is strongly contracting with rate `ρ`. -/
theorem dt_invariance_perp_contraction {s : Seminorm ℝ (Fin n → ℝ)}
    {f : ℕ → (Fin n → ℝ) → (Fin n → ℝ)} {ρ : ℝ}
    (hsemi : IsStronglyOneStepSemicontractingDT s f Set.univ ρ) :
    (∀ k : ℕ, ∀ y : OrthSpace s,
      DifferentiableAt ℝ (perpFieldOrth s (f k)) y ∧
        ‖fderiv ℝ (perpFieldOrth s (f k)) y‖ ≤ ρ) ∧
      (∀ k : ℕ, ∀ x y : OrthSpace s,
        ‖perpFieldOrth s (f k) x - perpFieldOrth s (f k) y‖ ≤ ρ * ‖x - y‖) :=
  let h1 := (isStronglyOneStepSemicontractingDT_iff s f Set.univ ρ).mp hsemi
  let hk := fun k ↦ perpFieldOrth_contraction_of_hasFDerivAt
    (fun y ↦ hasFDerivAt_perpFieldOrth (h1.2.2.1 k y.val trivial))
    (fun y ↦ h1.2.2.2 k y.val trivial)
  ⟨fun k ↦ (hk k).1, fun k ↦ (hk k).2⟩

/-- Multi-step ($m \ge 1$) trajectory contraction bound along $m$-step multiples:
$\seminorm{x(mk) - y(mk)} \le \rho^k \seminorm{x(0) - y(0)}$. -/
theorem dt_invariance_trajectory_bound {s : Seminorm ℝ (Fin n → ℝ)}
    {f : ℕ → (Fin n → ℝ) → (Fin n → ℝ)} {m : ℕ} {ρ : ℝ}
    (hinv : ∀ k : ℕ, IsSubspaceInvariantOn (f k) (seminormKernel s) Set.univ)
    (hsemi : IsStronglySemicontractingDT s f Set.univ m ρ)
    {x y : ℕ → Fin n → ℝ} (hx : IsDTSystemTrajectory f x) (hy : IsDTSystemTrajectory f y)
    (k : ℕ) : s (x (m * k) - y (m * k)) ≤ ρ ^ k * s (x 0 - y 0) := by
  let K := seminormKernel s
  induction k with
  | zero => simp
  | succ k ih =>
      let k₀ := m * k; have hinv_flow := isSubspaceInvariantOn_dtFlow hinv k₀ m
      have hstep_traj : ∀ {z : ℕ → Fin n → ℝ}, IsDTSystemTrajectory f z →
          toOrthSpace s (z (k₀ + m)) = perpFieldOrth s (dtFlow f k₀ m) (toOrthSpace s (z k₀)) := by
        intro z hz; apply OrthSpace.ext
        rw [val_toOrthSpace, val_perpFieldOrth, ← hz.dtFlow_eq k₀ m]
        have hzero : orthProjMatrix K *ᵥ
            (dtFlow f k₀ m (z k₀) - dtFlow f k₀ m (perpProj K (z k₀))) = 0 := by
          rw [orthProjMatrix_mulVec_eq_zero_iff]
          simpa only [add_comm, parProj_add_perpProj] using
            hinv_flow (perpProj K (z k₀)) trivial (parProj K (z k₀)) (parProj_mem K (z k₀))
        rw [mulVec_sub, sub_eq_zero] at hzero; rw [perpProj_def, perpField_def]; exact hzero
      have hcon := (perpFieldOrth_contraction_of_hasFDerivAt
        (fun z ↦ hasFDerivAt_perpFieldOrth (hsemi.2.2.2.1 k₀ z.val trivial))
        (fun z ↦ hsemi.2.2.2.2 k₀ z.val trivial)).2 (toOrthSpace s (x k₀)) (toOrthSpace s (y k₀))
      have hstep : s (x (m * (k + 1)) - y (m * (k + 1))) ≤ ρ * s (x k₀ - y k₀) := by
        rw [show m * (k + 1) = k₀ + m by ring, ← norm_toOrthSpace s (x (k₀ + m) - y (k₀ + m)),
          toOrthSpace_sub, hstep_traj hx, hstep_traj hy]
        rwa [← toOrthSpace_sub, norm_toOrthSpace] at hcon
      exact (hstep.trans (mul_le_mul_of_nonneg_left ih hsemi.2.1)).trans_eq (by ring)

/-- One-step trajectory contraction bound (`m = 1`) in  part (iii). -/
theorem dt_invariance_trajectory_bound_one_step {s : Seminorm ℝ (Fin n → ℝ)}
    {f : ℕ → (Fin n → ℝ) → (Fin n → ℝ)} {ρ : ℝ}
    (hinv : ∀ k : ℕ, IsSubspaceInvariantOn (f k) (seminormKernel s) Set.univ)
    (hsemi : IsStronglyOneStepSemicontractingDT s f Set.univ ρ)
    {x y : ℕ → Fin n → ℝ} (hx : IsDTSystemTrajectory f x) (hy : IsDTSystemTrajectory f y)
    (k : ℕ) : s (x k - y k) ≤ ρ ^ k * s (x 0 - y 0) := by
  simpa only [one_mul] using dt_invariance_trajectory_bound hinv hsemi hx hy k

/-- Combined Theorem  (`main.tex:1540–1555`) for $m = 1$ systems. -/
theorem dt_semicontracting_invariance {s : Seminorm ℝ (Fin n → ℝ)}
    {f : ℕ → (Fin n → ℝ) → (Fin n → ℝ)} {ρ : ℝ}
    (hinv : ∀ k : ℕ, IsSubspaceInvariantOn (f k) (seminormKernel s) Set.univ)
    (hsemi : IsStronglyOneStepSemicontractingDT s f Set.univ ρ) :
    (∀ x : ℕ → Fin n → ℝ, IsDTSystemTrajectory f x → ∀ k : ℕ,
      parProj (seminormKernel s) (x (k + 1)) =
          parField (seminormKernel s) (f k)
            (parProj (seminormKernel s) (x k) + perpProj (seminormKernel s) (x k)) ∧
        perpProj (seminormKernel s) (x (k + 1)) =
          perpField (seminormKernel s) (f k) (perpProj (seminormKernel s) (x k))) ∧
      (∀ k : ℕ, ∀ x y : OrthSpace s,
        ‖perpFieldOrth s (f k) x - perpFieldOrth s (f k) y‖ ≤ ρ * ‖x - y‖) ∧
      (∀ x y : ℕ → Fin n → ℝ, IsDTSystemTrajectory f x → IsDTSystemTrajectory f y → ∀ k : ℕ,
        s (x k - y k) ≤ ρ ^ k * s (x 0 - y 0)) :=
  ⟨fun _ hx k ↦ dt_invariance_cascade hinv hx k, (dt_invariance_perp_contraction hsemi).2,
    fun _ _ hx hy k ↦ dt_invariance_trajectory_bound_one_step hinv hsemi hx hy k⟩

/-- Explicit $m = 2$ counterexample showing single-step contraction (`k = 1`) at rate $\sqrt{\rho}$
(or $\rho$) in  fails when $f$ is two-step strongly semicontracting. -/
theorem exists_not_contrperpdy_step_one_of_two_step :
    ∃ (s : Seminorm ℝ (Fin 2 → ℝ)) (f : ℕ → (Fin 2 → ℝ) → (Fin 2 → ℝ))
      (x y : ℕ → Fin 2 → ℝ) (ρ : ℝ),
      (∀ k : ℕ, IsSubspaceInvariantOn (f k) (seminormKernel s) Set.univ) ∧
      IsStronglySemicontractingDT s f Set.univ 2 ρ ∧
      IsDTSystemTrajectory f x ∧ IsDTSystemTrajectory f y ∧
      ¬ (s (x 1 - y 1) ≤ Real.sqrt ρ * s (x 0 - y 0)) ∧
      ¬ (s (x 1 - y 1) ≤ ρ * s (x 0 - y 0)) := by
  let s : Seminorm ℝ (Fin 2 → ℝ) := weightedSeminorm 2 (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 2; 0, 0]
  let f : ℕ → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun _ x ↦ A *ᵥ x
  let x : ℕ → Fin 2 → ℝ := fun k ↦ dtFlow f 0 k ![0, 1]; let y : ℕ → Fin 2 → ℝ := fun _ ↦ 0
  have hker : seminormKernel s = ⊥ := by ext z; simp [s]
  have hinv : ∀ k : ℕ, IsSubspaceInvariantOn (f k) (seminormKernel s) Set.univ :=
    fun _ _ _ v hv ↦ by rw [hker, Submodule.mem_bot] at hv ⊢; simp [f, hv]
  have hflow2 : ∀ k : ℕ, dtFlow f k 2 = fun _ ↦ (0 : Fin 2 → ℝ) := fun k ↦ by
    ext z i; rw [dtFlow_two]; dsimp [f]; rw [mulVec_mulVec]
    have hA2 : A * A = 0 := by ext a b; fin_cases a <;> fin_cases b <;> simp [A, Matrix.mul_apply]
    simp [hA2]
  have hsemi : IsStronglySemicontractingDT s f Set.univ 2 (1 / 4) := by
    refine ⟨by norm_num, by norm_num, by norm_num, fun k _ _ ↦ ?_, fun k z _ ↦ ?_⟩
    · rw [hflow2 k]; exact differentiableAt_const _
    · have hjac : jacobianMatrix (dtFlow f k 2) z = 0 := by
        rw [hflow2 k]; ext i j; simp [jacobianMatrix_def]
      obtain ⟨_, _, _, hmax⟩ := exists_isMaxOn_inducedSeminorm s 0
      linarith [hjac ▸ show inducedSeminorm s (0 : Matrix (Fin 2) (Fin 2) ℝ) = 0 by
        simpa using hmax]
  have hs0 : s (x 0 - y 0) = 1 := by
    rw [show x 0 - y 0 = ![(0 : ℝ), 1] by simp [x, y],
      show s ![(0 : ℝ), 1] = ‖WithLp.toLp 2 ![(0 : ℝ), 1]‖ by simp [s], PiLp.norm_eq_of_L2]
    norm_num
  have hs1 : s (x 1 - y 1) = 2 := by
    have hx1 : x 1 - y 1 = ![(2 : ℝ), 0] := by
      simp only [x, y, dtFlow_one, sub_zero, f]; ext i; fin_cases i <;> simp [A, mulVec, dotProduct]
    rw [hx1, show s ![(2 : ℝ), 0] = ‖WithLp.toLp 2 ![(2 : ℝ), 0]‖ by simp [s], PiLp.norm_eq_of_L2]
    simp only [Real.norm_eq_abs, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num; rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨s, f, x, y, 1 / 4, hinv, hsemi, fun k ↦ by dsimp [x]; rw [dtFlow_succ, zero_add],
    fun k ↦ by simp [y, f], by rw [hs0, hs1, hsqrt]; norm_num, by rw [hs0, hs1]; norm_num⟩

end DiscreteTimeInvariance

/-! ### 5. Discrete-time conservation theorem (`the:dt_perpcontraction`) -/

section DiscreteTimeConservation

/-- Part (i) of Theorem : cascade decomposition when
`orthComplement (seminormKernel s)` is `f`-invariant. -/
theorem dt_conservation_cascade {s : Seminorm ℝ (Fin n → ℝ)}
    {f : ℕ → (Fin n → ℝ) → (Fin n → ℝ)}
    (hinv : ∀ k : ℕ, IsSubspaceInvariantOn (f k) (orthComplement (seminormKernel s)) Set.univ)
    {x : ℕ → Fin n → ℝ} (hx : IsDTSystemTrajectory f x) (k : ℕ) :
    parProj (seminormKernel s) (x (k + 1)) =
        parField (seminormKernel s) (f k) (parProj (seminormKernel s) (x k)) ∧
      perpProj (seminormKernel s) (x (k + 1)) =
        perpField (seminormKernel s) (f k)
          (parProj (seminormKernel s) (x k) + perpProj (seminormKernel s) (x k)) := by
  let K := seminormKernel s
  refine ⟨?_, by rw [hx k, perpProj_def, perpField_def, parProj_add_perpProj]⟩
  have hzero : (1 - orthProjMatrix K) *ᵥ (f k (x k) - f k (parProj K (x k))) = 0 := by
    rw [← parProj_def, parProj_eq_zero_iff]
    simpa only [parProj_add_perpProj] using
      hinv k (parProj K (x k)) trivial (perpProj K (x k)) (perpProj_mem_orthComplement K (x k))
  rw [mulVec_sub, sub_eq_zero] at hzero; rw [hx k, parProj_def, parField_def, hzero]

/-- Part (ii) of Theorem : for fixed `x_par`,
`y ↦ perpFieldOrth s (fun z ↦ f k (x_par + z)) y` is strongly contracting on `OrthSpace s`. -/
theorem dt_conservation_perp_contraction {s : Seminorm ℝ (Fin n → ℝ)}
    {f : ℕ → (Fin n → ℝ) → (Fin n → ℝ)} {ρ : ℝ}
    (hsemi : IsStronglyOneStepSemicontractingDT s f Set.univ ρ)
    (k : ℕ) (x_par : Fin n → ℝ) :
    (∀ y : OrthSpace s,
      DifferentiableAt ℝ (perpFieldOrth s (fun z ↦ f k (x_par + z))) y ∧
        ‖fderiv ℝ (perpFieldOrth s (fun z ↦ f k (x_par + z))) y‖ ≤ ρ) ∧
      (∀ x y : OrthSpace s,
        ‖perpFieldOrth s (fun z ↦ f k (x_par + z)) x -
            perpFieldOrth s (fun z ↦ f k (x_par + z)) y‖ ≤ ρ * ‖x - y‖) :=
  let h1 := (isStronglyOneStepSemicontractingDT_iff s f Set.univ ρ).mp hsemi
  perpFieldOrth_contraction_of_hasFDerivAt
    (fun y ↦ hasFDerivAt_perpFieldOrth_shift x_par (h1.2.2.1 k (x_par + y.val) trivial))
    (fun y ↦ h1.2.2.2 k (x_par + y.val) trivial)

/-- Part (iii) of Theorem : discrete-time ISS step bound. -/
theorem dt_conservation_iss_step_bound {s : Seminorm ℝ (Fin n → ℝ)}
    {f : ℕ → (Fin n → ℝ) → (Fin n → ℝ)} {ρ ℓ : ℝ}
    {dK : (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    (hsemi : IsStronglyOneStepSemicontractingDT s f Set.univ ρ)
    (hLip : ∀ k : ℕ, ∀ u ∈ seminormKernel s, ∀ v ∈ seminormKernel s,
      ∀ z ∈ orthComplement (seminormKernel s),
        s (perpField (seminormKernel s) (f k) (u + z) -
          perpField (seminormKernel s) (f k) (v + z)) ≤ ℓ * dK u v)
    {x y : ℕ → Fin n → ℝ} (hx : IsDTSystemTrajectory f x) (hy : IsDTSystemTrajectory f y)
    (k : ℕ) :
    s (x (k + 1) - y (k + 1)) ≤
      ρ * s (x k - y k) +
        ℓ * dK (parProj (seminormKernel s) (x k)) (parProj (seminormKernel s) (y k)) := by
  let K := seminormKernel s; let x_par := parProj K (x k); let y_par := parProj K (y k)
  let x_perp := toOrthSpace s (x k); let y_perp := toOrthSpace s (y k)
  have hsplit : x (k + 1) - y (k + 1) = (f k (x_par + x_perp.val) - f k (y_par + x_perp.val)) +
      (f k (y_par + x_perp.val) - f k (y_par + y_perp.val)) := by
    have hxt : x_par + x_perp.val = x k := parProj_add_perpProj K (x k)
    have hyt : y_par + y_perp.val = y k := parProj_add_perpProj K (y k)
    rw [hx k, hy k, hxt, hyt]; abel
  have h1 : s (f k (x_par + x_perp.val) - f k (y_par + x_perp.val)) ≤ ℓ * dK x_par y_par := by
    rw [← seminorm_orthProjMatrix_mulVec, mulVec_sub]
    exact hLip k x_par (parProj_mem K (x k)) y_par (parProj_mem K (y k)) x_perp.val x_perp.mem
  have h2 : s (f k (y_par + x_perp.val) - f k (y_par + y_perp.val)) ≤ ρ * s (x k - y k) := by
    rw [← norm_toOrthSpace s (f k (y_par + x_perp.val) - f k (y_par + y_perp.val)), toOrthSpace_sub]
    have hcon := (dt_conservation_perp_contraction hsemi k y_par).2 x_perp y_perp
    rwa [← toOrthSpace_sub, norm_toOrthSpace] at hcon
  exact (hsplit ▸ map_add_le_add s _ _).trans (by linarith)

/-- Combined statement of Theorem  (`main.tex:1609–1633`). -/
theorem dt_semicontracting_conservation {s : Seminorm ℝ (Fin n → ℝ)}
    {f : ℕ → (Fin n → ℝ) → (Fin n → ℝ)} {ρ ℓ : ℝ}
    {dK : (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    (hinv : ∀ k : ℕ, IsSubspaceInvariantOn (f k) (orthComplement (seminormKernel s)) Set.univ)
    (hsemi : IsStronglyOneStepSemicontractingDT s f Set.univ ρ)
    (hLip : ∀ k : ℕ, ∀ u ∈ seminormKernel s, ∀ v ∈ seminormKernel s,
      ∀ z ∈ orthComplement (seminormKernel s),
        s (perpField (seminormKernel s) (f k) (u + z) -
          perpField (seminormKernel s) (f k) (v + z)) ≤ ℓ * dK u v) :
    (∀ x : ℕ → Fin n → ℝ, IsDTSystemTrajectory f x → ∀ k : ℕ,
      parProj (seminormKernel s) (x (k + 1)) =
          parField (seminormKernel s) (f k) (parProj (seminormKernel s) (x k)) ∧
        perpProj (seminormKernel s) (x (k + 1)) =
          perpField (seminormKernel s) (f k)
            (parProj (seminormKernel s) (x k) + perpProj (seminormKernel s) (x k))) ∧
      (∀ k : ℕ, ∀ x_par ∈ seminormKernel s, ∀ x y : OrthSpace s,
        ‖perpFieldOrth s (fun z ↦ f k (x_par + z)) x -
            perpFieldOrth s (fun z ↦ f k (x_par + z)) y‖ ≤ ρ * ‖x - y‖) ∧
      (∀ x y : ℕ → Fin n → ℝ, IsDTSystemTrajectory f x → IsDTSystemTrajectory f y → ∀ k : ℕ,
        s (x (k + 1) - y (k + 1)) ≤
          ρ * s (x k - y k) +
            ℓ * dK (parProj (seminormKernel s) (x k)) (parProj (seminormKernel s) (y k))) :=
  ⟨fun _ hx k ↦ dt_conservation_cascade hinv hx k,
    fun k x_par _ x y ↦ (dt_conservation_perp_contraction hsemi k x_par).2 x y,
    fun _ _ hx hy k ↦ dt_conservation_iss_step_bound hsemi hLip hx hy k⟩

end DiscreteTimeConservation

/-! ### 6. Continuous-time semicontractivity, `mythe:ctcontrperpdy`, and conservation theorem -/

section ContinuousTimeDefs

/-- Continuous-time trajectory predicate $\dot{x}(t) = f(t, x(t))$ on $[0, \infty)$. -/
def IsCTSystemTrajectory (f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (x : ℝ → Fin n → ℝ) : Prop :=
  ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (f t (x t)) (Set.Ici 0) t
theorem isCTSystemTrajectory_iff (f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (x : ℝ → Fin n → ℝ) :
    IsCTSystemTrajectory f x ↔
      ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (f t (x t)) (Set.Ici 0) t := by rfl

theorem isCTSystemTrajectory_of_hasDerivAt {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    {x : ℝ → Fin n → ℝ} (hx : ∀ t : ℝ, 0 ≤ t → HasDerivAt x (f t (x t)) t) :
    IsCTSystemTrajectory f x := fun t ht ↦ (hx t ht).hasDerivWithinAt

theorem IsCTSystemTrajectory.continuousOn {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    {x : ℝ → Fin n → ℝ} (hx : IsCTSystemTrajectory f x) : ContinuousOn x (Set.Ici 0) :=
  fun t ht ↦ (hx t ht).continuousWithinAt

/-- Definition (`main.tex:1842–1846`): $f$ is *strongly infinitesimally semicontracting* with
rate $c > 0$ on $C$ if $\mu_{\seminorm{\cdot}}(Df(t, x)) \le -c$ for all $t \ge 0$ and $x \in C$. -/
def IsStronglySemicontractingCT (s : Seminorm ℝ (Fin n → ℝ))
    (f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (C : Set (Fin n → ℝ)) (c : ℝ) : Prop :=
  0 < c ∧
    (∀ t : ℝ, 0 ≤ t → ∀ x ∈ C, DifferentiableAt ℝ (f t) x) ∧
    (∀ t : ℝ, 0 ≤ t → ContinuousOn (jacobianMatrix (f t)) C) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ x ∈ C, logSeminorm s (jacobianMatrix (f t) x) ≤ -c)
theorem isStronglySemicontractingCT_iff (s : Seminorm ℝ (Fin n → ℝ))
    (f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (C : Set (Fin n → ℝ)) (c : ℝ) :
    IsStronglySemicontractingCT s f C c ↔
      0 < c ∧ (∀ t : ℝ, 0 ≤ t → ∀ x ∈ C, DifferentiableAt ℝ (f t) x) ∧
        (∀ t : ℝ, 0 ≤ t → ContinuousOn (jacobianMatrix (f t)) C) ∧
        (∀ t : ℝ, 0 ≤ t → ∀ x ∈ C, logSeminorm s (jacobianMatrix (f t) x) ≤ -c) := by rfl

theorem isStronglySemicontractingCT_of_contDiff {s : Seminorm ℝ (Fin n → ℝ)}
    {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)} {c : ℝ} (hc : 0 < c)
    (hf : ∀ t : ℝ, 0 ≤ t → ContDiff ℝ 1 (f t))
    (hbound : ∀ t : ℝ, 0 ≤ t → ∀ x : Fin n → ℝ, logSeminorm s (jacobianMatrix (f t) x) ≤ -c) :
    IsStronglySemicontractingCT s f Set.univ c :=
  ⟨hc, fun t ht x _ ↦ (hf t ht).differentiable one_ne_zero x,
    fun t ht ↦ continuous_jacobianMatrix_of_continuous_fderiv
      ((hf t ht).continuous_fderiv one_ne_zero).continuousOn, fun t ht x _ ↦ hbound t ht x⟩

theorem isStronglySemicontractingCT_of_hasFDerivAt {s : Seminorm ℝ (Fin n → ℝ)}
    {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)} {Df : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {C : Set (Fin n → ℝ)} {c : ℝ} (hc : 0 < c)
    (hf : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ C,
      HasFDerivAt (f t) (Matrix.toLin' (Df t x)).toContinuousLinearMap x)
    (hcont : ∀ t : ℝ, 0 ≤ t → ContinuousOn (Df t) C)
    (hbound : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ C, logSeminorm s (Df t x) ≤ -c) :
    IsStronglySemicontractingCT s f C c :=
  ⟨hc, fun t ht x hx ↦ (hf t ht x hx).differentiableAt,
    fun t ht ↦ (hcont t ht).congr fun x hx ↦ jacobianMatrix_eq_of_hasFDerivAt (hf t ht x hx),
    fun t ht x hx ↦ (jacobianMatrix_eq_of_hasFDerivAt (hf t ht x hx)).symm ▸ hbound t ht x hx⟩

theorem IsStronglySemicontractingCT.seminormKernel_ne_top {s : Seminorm ℝ (Fin n → ℝ)}
    {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)} {C : Set (Fin n → ℝ)} {c : ℝ}
    (hsemi : IsStronglySemicontractingCT s f C c) (hC : C.Nonempty) : seminormKernel s ≠ ⊤ := by
  intro htop
  have hsub : Subsingleton (OrthSpace s) := ⟨fun u v ↦ OrthSpace.ext (by
    rw [eq_zero_of_mem_inter_orthComplement (htop ▸ trivial) u.mem,
      eq_zero_of_mem_inter_orthComplement (htop ▸ trivial) v.mem])⟩
  obtain ⟨x₀, hx₀⟩ := hC; have hle := hsemi.2.2.2 0 le_rfl x₀ hx₀
  have hlog0 : logSeminorm s (jacobianMatrix (f 0) x₀) = 0 := by
    rw [logSeminorm_def, NormedSpace.normTangentPos_def,
      show (1 : OrthSpace s →L[ℝ] OrthSpace s) = 0 from Subsingleton.elim _ _,
      show projRestrictCLM s (jacobianMatrix (f 0) x₀) = 0 from Subsingleton.elim _ _,
      show ((fun t : ℝ ↦ (‖(0 : OrthSpace s →L[ℝ] OrthSpace s) + t • 0‖ -
        ‖(0 : OrthSpace s →L[ℝ] OrthSpace s)‖) / t) '' Set.Ioi 0) = {0} by ext r; simp,
      csInf_singleton]
  linarith [hsemi.1]

end ContinuousTimeDefs

section CoppelDiniHelpers

private lemma continuous_projRestrictCLM (s : Seminorm ℝ (Fin n → ℝ)) :
    Continuous (projRestrictCLM s) :=
  ({ toFun := projRestrictCLM s, map_add' := projRestrictCLM_add s,
     map_smul' := fun c A ↦ projRestrictCLM_smul s c A } :
      Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] _).continuous_of_finiteDimensional
private lemma continuousOn_inducedSeminorm_of_continuousOn {s : Seminorm ℝ (Fin n → ℝ)}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {I : Set ℝ} (hA : ContinuousOn A I) :
    ContinuousOn (fun α ↦ inducedSeminorm s (A α)) I :=
  ((continuous_norm.comp (continuous_projRestrictCLM s)).comp_continuousOn hA).congr
    fun α _ ↦ inducedSeminorm_eq_opNorm s (A α)
private lemma continuousOn_one_add_smul {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA : ContinuousOn A (Set.Icc 0 1)) (c : ℝ) :
    ContinuousOn (fun α ↦ (1 : Matrix (Fin n) (Fin n) ℝ) + c • A α) (Set.Icc 0 1) :=
  (continuousOn_const (c := (1 : Matrix (Fin n) (Fin n) ℝ))).add
    ((continuousOn_const (c := c)).smul hA)
private lemma intervalIntegrable_inducedSeminorm {s : Seminorm ℝ (Fin n → ℝ)}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : ContinuousOn A (Set.Icc 0 1)) :
    IntervalIntegrable (fun α ↦ inducedSeminorm s (A α)) volume 0 1 :=
  intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one |>.mpr
    (continuousOn_inducedSeminorm_of_continuousOn hA).integrableOn_Icc
private lemma norm_logSeminorm_le_inducedSeminorm {s : Seminorm ℝ (Fin n → ℝ)}
    (M : Matrix (Fin n) (Fin n) ℝ) : ‖logSeminorm s M‖ ≤ inducedSeminorm s M := by
  have ha := NormedSpace.neg_norm_le_normTangentNeg (1 : OrthSpace s →L[ℝ] _) (projRestrictCLM s M)
  have hb := NormedSpace.normTangentNeg_le_normTangentPos (1 : OrthSpace s →L[ℝ] _)
    (projRestrictCLM s M)
  rw [← inducedSeminorm_eq_opNorm] at ha; rw [← logSeminorm_def] at hb
  rw [Real.norm_eq_abs, abs_le]; exact ⟨ha.trans hb, logSeminorm_le_inducedSeminorm s M⟩
private lemma norm_sub_div_le_inducedSeminorm {s : Seminorm ℝ (Fin n → ℝ)}
    (hker : seminormKernel s ≠ ⊤) (M : Matrix (Fin n) (Fin n) ℝ) {h : ℝ}
    (hh0 : 0 < h) (hh1 : h ≤ 1) :
    ‖(inducedSeminorm s (1 + h • M) - 1) / h‖ ≤ inducedSeminorm s M := by
  have : Nontrivial (OrthSpace s) := nontrivial_orthSpace_of_ne_top hker
  have hlow : -inducedSeminorm s M ≤ (inducedSeminorm s (1 + h • M) - 1) / h :=
    (abs_le.mp (Real.norm_eq_abs _ ▸ norm_logSeminorm_le_inducedSeminorm (s := s) M)).1.trans
      (logSeminorm_le_div hker M hh0)
  have hhigh : (inducedSeminorm s (1 + h • M) - 1) / h ≤ inducedSeminorm s M := by
    have hmono := monotoneOn_inducedSeminorm_sub_div hker M hh0 (Set.mem_Ioi.mpr zero_lt_one) hh1
    have hid : ‖(1 : OrthSpace s →L[ℝ] OrthSpace s)‖ = 1 := ContinuousLinearMap.norm_id
    have hop : inducedSeminorm s (1 + (1 : ℝ) • M) ≤ 1 + inducedSeminorm s M := by
      rw [one_smul, inducedSeminorm_eq_opNorm, projRestrictCLM_add, projRestrictCLM_one,
        inducedSeminorm_eq_opNorm]
      exact (norm_add_le _ _).trans_eq (by rw [hid])
    exact hmono.trans (by linarith)
  rw [Real.norm_eq_abs, abs_le]; exact ⟨hlow, hhigh⟩
private lemma intervalIntegrable_logSeminorm {s : Seminorm ℝ (Fin n → ℝ)}
    (hker : seminormKernel s ≠ ⊤) {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA_cont : ContinuousOn A (Set.Icc 0 1)) :
    IntervalIntegrable (fun α ↦ logSeminorm s (A α)) volume 0 1 := by
  let seq : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hseq : Tendsto seq atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun k ↦ div_pos one_pos (by positivity)⟩
  have hlog_meas :
      AEStronglyMeasurable (fun α ↦ logSeminorm s (A α)) (volume.restrict (Ioc 0 1)) :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun k ↦ (((continuousOn_inducedSeminorm_of_continuousOn
        (continuousOn_one_add_smul hA_cont (seq k))).sub continuousOn_const).div_const
          (seq k) |>.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      (Eventually.of_forall fun α ↦ (tendsto_logSeminorm hker (A α)).comp hseq)
  have hlog_bound : ∀ᵐ α ∂(volume.restrict (Ioc 0 1)),
      ‖logSeminorm s (A α)‖ ≤ inducedSeminorm s (A α) := (ae_restrict_iff' measurableSet_Ioc).mpr
    (Eventually.of_forall fun α _ ↦ norm_logSeminorm_le_inducedSeminorm (A α))
  exact ⟨(intervalIntegrable_inducedSeminorm hA_cont).1.mono' hlog_meas hlog_bound, by
    rw [Set.Ioc_eq_empty (not_lt.mpr zero_le_one)]; exact integrableOn_empty⟩
private lemma tendsto_integral_logSeminorm {s : Seminorm ℝ (Fin n → ℝ)}
    (hker : seminormKernel s ≠ ⊤) {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA_cont : ContinuousOn A (Set.Icc 0 1)) :
    Tendsto (fun h ↦ ∫ α in (0 : ℝ)..1, (inducedSeminorm s (1 + h • A α) - 1) / h)
      (𝓝[>] 0) (𝓝 (∫ α in (0 : ℝ)..1, logSeminorm s (A α))) := by
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun α ↦ inducedSeminorm s (A α)) ?_ ?_ (intervalIntegrable_inducedSeminorm hA_cont)
    (Eventually.of_forall fun α _ ↦ tendsto_logSeminorm hker (A α))
  · exact Eventually.of_forall fun h ↦ (((continuousOn_inducedSeminorm_of_continuousOn
      (continuousOn_one_add_smul hA_cont h)).sub continuousOn_const).div_const h |>.mono
        (uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸
          Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_uIoc
  · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with h hh
    exact Eventually.of_forall fun α _ ↦ norm_sub_div_le_inducedSeminorm hker (A α) hh.1 hh.2
private lemma norm_add_smul_integral_sub_div_le {s : Seminorm ℝ (Fin n → ℝ)}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA_cont : ContinuousOn A (Set.Icc 0 1))
    (z₀ : OrthSpace s) {h : ℝ} (hh : 0 < h) :
    (‖z₀ + h • ∫ α in (0 : ℝ)..1, projRestrictCLM s (A α) z₀‖ - ‖z₀‖) / h ≤
      (∫ α in (0 : ℝ)..1, (inducedSeminorm s (1 + h • A α) - 1) / h) * ‖z₀‖ := by
  have hIcc : Set.uIcc (0 : ℝ) 1 = Set.Icc 0 1 := uIcc_of_le zero_le_one
  have hpr : ContinuousOn (fun α ↦ projRestrictCLM s (A α)) (Set.Icc 0 1) :=
    (continuous_projRestrictCLM s).comp_continuousOn hA_cont
  have happ : ∀ {g : ℝ → OrthSpace s →L[ℝ] OrthSpace s}, ContinuousOn g (Set.Icc 0 1) →
      IntervalIntegrable (fun α ↦ g α z₀) volume 0 1 := fun {g} hg ↦
    (((ContinuousLinearMap.apply ℝ (OrthSpace s) z₀).continuous.comp_continuousOn hg).mono
      hIcc.le).intervalIntegrable
  have hint_sv : IntervalIntegrable (fun α ↦ h • projRestrictCLM s (A α) z₀) volume 0 1 :=
    (happ hpr).smul h
  have hsum_int : z₀ + h • ∫ α in (0 : ℝ)..1, projRestrictCLM s (A α) z₀ =
      ∫ α in (0 : ℝ)..1, (1 + h • projRestrictCLM s (A α)) z₀ := by
    nth_rw 1 [show z₀ = ∫ _ in (0 : ℝ)..1, z₀ by simp]
    rw [← intervalIntegral.integral_smul h _,
      ← intervalIntegral.integral_add intervalIntegrable_const hint_sv]; rfl
  have hint_i : IntervalIntegrable (fun α ↦ inducedSeminorm s (1 + h • A α)) volume 0 1 :=
    ((continuousOn_inducedSeminorm_of_continuousOn (continuousOn_one_add_smul hA_cont h)).mono
      hIcc.le).intervalIntegrable
  have hnorm_le : ‖z₀ + h • ∫ α in (0 : ℝ)..1, projRestrictCLM s (A α) z₀‖ ≤
      (∫ α in (0 : ℝ)..1, inducedSeminorm s (1 + h • A α)) * ‖z₀‖ := by
    rw [hsum_int]
    calc ‖∫ α in (0 : ℝ)..1, (1 + h • projRestrictCLM s (A α)) z₀‖
        ≤ ∫ α in (0 : ℝ)..1, ‖(1 + h • projRestrictCLM s (A α)) z₀‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ ∫ α in (0 : ℝ)..1, inducedSeminorm s (1 + h • A α) * ‖z₀‖ := by
          refine intervalIntegral.integral_mono zero_le_one (happ ((continuousOn_const (c :=
            (1 : OrthSpace s →L[ℝ] OrthSpace s))).add ((continuousOn_const (c := h)).smul
              hpr))).norm (hint_i.mul_const ‖z₀‖) fun α ↦ ?_
          have hlin : (1 : OrthSpace s →L[ℝ] OrthSpace s) + h • projRestrictCLM s (A α) =
              projRestrictCLM s (1 + h • A α) := by
            rw [projRestrictCLM_add, projRestrictCLM_one, projRestrictCLM_smul]
          rw [hlin]
          exact (ContinuousLinearMap.le_opNorm _ z₀).trans_eq (by rw [← inducedSeminorm_eq_opNorm])
      _ = (∫ α in (0 : ℝ)..1, inducedSeminorm s (1 + h • A α)) * ‖z₀‖ :=
          intervalIntegral.integral_mul_const _ _
  have hint_eq : ∫ α in (0 : ℝ)..1, (inducedSeminorm s (1 + h • A α) - 1) / h =
      ((∫ α in (0 : ℝ)..1, inducedSeminorm s (1 + h • A α)) - 1) / h := by
    rw [intervalIntegral.integral_div,
      intervalIntegral.integral_sub hint_i intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, one_smul]
  rw [hint_eq, div_le_iff₀ hh, mul_assoc, mul_comm ‖z₀‖ h, ← mul_assoc, div_mul_cancel₀ _ hh.ne']
  linarith
private lemma coppel_dini_slope_bound {s : Seminorm ℝ (Fin n → ℝ)}
    (hker : seminormKernel s ≠ ⊤) {z : ℝ → OrthSpace s} {t c : ℝ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA_cont : ContinuousOn A (Set.Icc 0 1))
    (hA_log : ∀ α ∈ Set.Icc (0 : ℝ) 1, logSeminorm s (A α) ≤ -c) (w_rem : OrthSpace s)
    (hz : HasDerivWithinAt z
      ((∫ α in (0 : ℝ)..1, projRestrictCLM s (A α) (z t)) + w_rem) (Set.Ioi t) t) :
    ∃ L ≤ -c, ∃ ψ : ℝ → ℝ, (∀ᶠ τ in 𝓝[>] t, slope (fun τ ↦ ‖z τ‖) t τ ≤ ψ τ) ∧
      Tendsto ψ (𝓝[>] t) (𝓝 (L * ‖z t‖ + ‖w_rem‖)) := by
  let L : ℝ := ∫ α in (0 : ℝ)..1, logSeminorm s (A α)
  let v_main : OrthSpace s := ∫ α in (0 : ℝ)..1, projRestrictCLM s (A α) (z t)
  let r : ℝ → OrthSpace s := fun τ ↦ z τ - z t - (τ - t) • (v_main + w_rem)
  have hr_lim : Tendsto (fun τ ↦ ‖r τ‖ / (τ - t)) (𝓝[>] t) (𝓝 0) := by
    have hdiff_lim : Tendsto (fun τ ↦ ‖slope z t τ - (v_main + w_rem)‖) (𝓝[>] t) (𝓝 0) := by
      simpa only [v_main, sub_self, norm_zero] using (((hasDerivWithinAt_iff_tendsto_slope'
        (lt_irrefl t)).mp hz).sub (tendsto_const_nhds (x := v_main + w_rem))).norm
    refine hdiff_lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ (hτ : t < τ)
    have hpos : 0 < τ - t := sub_pos.mpr hτ
    rw [slope_def_module, show r τ = (τ - t) • ((τ - t)⁻¹ • (z τ - z t) - (v_main + w_rem)) by
      rw [smul_sub, smul_inv_smul₀ hpos.ne'], norm_smul, Real.norm_of_nonneg hpos.le,
      mul_comm (τ - t), mul_div_cancel_right₀ _ hpos.ne']
  let ψ : ℝ → ℝ := fun τ ↦ (∫ α in (0 : ℝ)..1, (inducedSeminorm s (1 + (τ - t) • A α) - 1) /
    (τ - t)) * ‖z t‖ + ‖w_rem‖ + ‖r τ‖ / (τ - t)
  have hL_le : L ≤ -c := by
    simpa [L] using intervalIntegral.integral_mono_on zero_le_one
      (intervalIntegrable_logSeminorm hker hA_cont) intervalIntegrable_const hA_log
  have hsub_t : Tendsto (fun τ : ℝ ↦ τ - t) (𝓝[>] t) (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨(by simpa [sub_self] using (continuous_sub_right t).tendsto t :
        Tendsto (fun τ : ℝ ↦ τ - t) (𝓝 t) (𝓝 0)).mono_left nhdsWithin_le_nhds,
      by filter_upwards [self_mem_nhdsWithin] with τ (hτ : t < τ); exact sub_pos.mpr hτ⟩
  have hψ_lim : Tendsto ψ (𝓝[>] t) (𝓝 (L * ‖z t‖ + ‖w_rem‖)) := by
    simpa [ψ] using (((tendsto_integral_logSeminorm hker hA_cont).comp hsub_t).mul_const
      ‖z t‖ |>.add (tendsto_const_nhds (x := ‖w_rem‖))).add hr_lim
  refine ⟨L, hL_le, ψ, ?_, hψ_lim⟩
  filter_upwards [self_mem_nhdsWithin] with τ (hτ : t < τ)
  have hpos : 0 < τ - t := sub_pos.mpr hτ
  have hnorm_le : ‖z τ‖ ≤ ‖z t + (τ - t) • v_main‖ + (τ - t) * ‖w_rem‖ + ‖r τ‖ := by
    have h1 := norm_add_le (z t + (τ - t) • v_main) ((τ - t) • w_rem + r τ)
    have h2 := norm_add_le ((τ - t) • w_rem) (r τ)
    have hz_eq : (z t + (τ - t) • v_main) + ((τ - t) • w_rem + r τ) = z τ := by
      dsimp [r]; rw [smul_add]; abel
    rw [hz_eq] at h1; rw [norm_smul, Real.norm_of_nonneg hpos.le] at h2; linarith
  have hmain := norm_add_smul_integral_sub_div_le hA_cont (z t) hpos
  rw [slope_def_field]
  have hdiv := div_le_div_of_nonneg_right (by linarith :
    ‖z τ‖ - ‖z t‖ ≤ ‖z t + (τ - t) • v_main‖ - ‖z t‖ + (τ - t) * ‖w_rem‖ + ‖r τ‖) hpos.le
  have heq : (‖z t + (τ - t) • v_main‖ - ‖z t‖ + (τ - t) * ‖w_rem‖ + ‖r τ‖) / (τ - t) =
      (‖z t + (τ - t) • v_main‖ - ‖z t‖) / (τ - t) + ‖w_rem‖ + ‖r τ‖ / (τ - t) := by
    field_simp [hpos.ne']
  rw [heq] at hdiv; dsimp [ψ, v_main] at hmain ⊢; linarith
private lemma ftc_orthSpace_segment {s : Seminorm ℝ (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} (hf : Differentiable ℝ f)
    (hDf : Continuous (jacobianMatrix f)) (u : Fin n → ℝ) (v : OrthSpace s) :
    toOrthSpace s (f (u + v.val) - f u) =
      ∫ α in (0 : ℝ)..1, projRestrictCLM s (jacobianMatrix f (u + α • v.val)) v := by
  let γ : ℝ → OrthSpace s := fun α ↦ toOrthSpaceCLM s (f (u + α • v.val))
  let γ' : ℝ → OrthSpace s := fun α ↦ projRestrictCLM s (jacobianMatrix f (u + α • v.val)) v
  have hderiv : ∀ α ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt γ (γ' α) α := fun α _ ↦ by
    have hline : HasDerivAt (fun a : ℝ ↦ u + a • v.val) v.val α := by
      simpa using ((hasDerivAt_id α).smul_const v.val).const_add u
    refine ((toOrthSpaceCLM s).hasFDerivAt.comp_hasDerivAt α
      ((hf (u + α • v.val)).hasFDerivAt.comp_hasDerivAt α hline)).congr_deriv (OrthSpace.ext ?_)
    dsimp [γ']; rw [toOrthSpaceCLM_apply, val_toOrthSpace, perpProj_def, projRestrictCLM_apply,
      ← jacobianMatrix_mulVec]
  have hint : IntervalIntegrable γ' volume 0 1 := (((ContinuousLinearMap.apply ℝ (OrthSpace s)
    v).continuous.comp ((continuous_projRestrictCLM s).comp (hDf.comp (continuous_const.add
      (continuous_id.smul continuous_const))))).continuousOn.mono
        (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]; dsimp [γ]
  rw [one_smul, zero_smul, add_zero, toOrthSpaceCLM_apply, toOrthSpaceCLM_apply, ← toOrthSpace_sub]
private lemma coppel_dini_of_segment {s : Seminorm ℝ (Fin n → ℝ)}
    (hker : seminormKernel s ≠ ⊤) {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : Differentiable ℝ f) (hDf : Continuous (jacobianMatrix f)) {c : ℝ}
    (hf_log : ∀ x : Fin n → ℝ, logSeminorm s (jacobianMatrix f x) ≤ -c)
    {z : ℝ → OrthSpace s} {t : ℝ} (u₀ : Fin n → ℝ) (w_rem : OrthSpace s)
    (hz : HasDerivWithinAt z (toOrthSpace s (f (u₀ + (z t).val) - f u₀) + w_rem)
      (Set.Ioi t) t) :
    ∃ L ≤ -c, ∃ ψ : ℝ → ℝ, (∀ᶠ τ in 𝓝[>] t, slope (fun τ ↦ ‖z τ‖) t τ ≤ ψ τ) ∧
      Tendsto ψ (𝓝[>] t) (𝓝 (L * ‖z t‖ + ‖w_rem‖)) := by
  have hA_cont : ContinuousOn (fun α : ℝ ↦ jacobianMatrix f (u₀ + α • (z t).val)) (Set.Icc 0 1) :=
    (hDf.comp (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
  exact coppel_dini_slope_bound hker hA_cont (fun _ _ ↦ hf_log _) w_rem
    (by rw [← ftc_orthSpace_segment hf hDf u₀ (z t)]; exact hz)

end CoppelDiniHelpers

/-! ### 7. Continuous-time invariance (`mythe:ctcontrperpdy`) and conservation theorems -/

section ContinuousTimeTheorems

/-- Part (i) of Theorem : cascade decomposition on $[0, \infty)$. -/
theorem ct_invariance_cascade {s : Seminorm ℝ (Fin n → ℝ)}
    {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    (hinv : ∀ t : ℝ, 0 ≤ t → IsSubspaceInvariantOn (f t) (seminormKernel s) Set.univ)
    {x : ℝ → Fin n → ℝ} (hx : IsCTSystemTrajectory f x) {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) :
    HasDerivWithinAt (fun τ ↦ parProj (seminormKernel s) (x τ))
        (parField (seminormKernel s) (f t)
          (parProj (seminormKernel s) (x t) + perpProj (seminormKernel s) (x t)))
        (Set.Ici 0) t ∧
      HasDerivWithinAt (fun τ ↦ perpProj (seminormKernel s) (x τ))
        (perpField (seminormKernel s) (f t) (perpProj (seminormKernel s) (x t)))
        (Set.Ici 0) t ∧
      HasDerivWithinAt (fun τ ↦ toOrthSpace s (x τ))
        (perpFieldOrth s (f t) (toOrthSpace s (x t))) (Set.Ici 0) t := by
  let K := seminormKernel s
  let P_par := (Matrix.mulVecLin (1 - orthProjMatrix K)).toContinuousLinearMap
  let P_perp := (Matrix.mulVecLin (orthProjMatrix K)).toContinuousLinearMap
  have heq : orthProjMatrix K *ᵥ f t (x t) = perpField K (f t) (perpProj K (x t)) := by
    have hzero : orthProjMatrix K *ᵥ (f t (x t) - f t (perpProj K (x t))) = 0 := by
      rw [orthProjMatrix_mulVec_eq_zero_iff]
      simpa only [add_comm, parProj_add_perpProj] using
        hinv t ht (perpProj K (x t)) trivial (parProj K (x t)) (parProj_mem K (x t))
    rw [mulVec_sub, sub_eq_zero] at hzero; rw [hzero, perpField_def]
  refine ⟨(P_par.hasFDerivAt.comp_hasDerivWithinAt t (hx t ht)).congr_deriv
      (by rw [parProj_add_perpProj, parField_def]; rfl),
    (P_perp.hasFDerivAt.comp_hasDerivWithinAt t (hx t ht)).congr_deriv heq,
    ((toOrthSpaceCLM s).hasFDerivAt.comp_hasDerivWithinAt t (hx t ht)).congr_deriv
      (OrthSpace.ext (by rw [toOrthSpaceCLM_apply, val_toOrthSpace, perpProj_def,
        val_perpFieldOrth, heq, val_toOrthSpace]))⟩

/-- Part (ii) of Theorem : strong infinitesimal contractivity of
$f_\perp$ on `OrthSpace s` and $\mu_{\seminorm{\cdot}}(\Pi_\perp Df(t, y)) \le -c$. -/
theorem ct_invariance_perp_logSeminorm {s : Seminorm ℝ (Fin n → ℝ)}
    {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)} {c : ℝ}
    (hsemi : IsStronglySemicontractingCT s f Set.univ c) (t : ℝ) (ht : 0 ≤ t) :
    (∀ y : OrthSpace s,
      HasFDerivAt (perpFieldOrth s (f t)) (projRestrictCLM s (jacobianMatrix (f t) y.val)) y ∧
        logSeminorm s (jacobianMatrix (f t) y.val) ≤ -c) ∧
      (∀ y : Fin n → ℝ,
        logSeminorm s (orthProjMatrix (seminormKernel s) * jacobianMatrix (f t) y) ≤ -c) :=
  ⟨fun y ↦ ⟨hasFDerivAt_perpFieldOrth (hsemi.2.1 t ht y.val trivial),
      hsemi.2.2.2 t ht y.val trivial⟩,
    fun y ↦ (logSeminorm_proj_orthProjMatrix s _).symm ▸ hsemi.2.2.2 t ht y trivial⟩

private lemma hasDerivAt_exp_const_mul (c τ : ℝ) :
    HasDerivAt (fun b : ℝ ↦ Real.exp (c * b)) (c * Real.exp (c * τ)) τ := by
  have hd := (Real.hasDerivAt_exp (c * τ)).comp τ ((hasDerivAt_id τ).const_mul c)
  change HasDerivAt (fun b : ℝ ↦ Real.exp (c * b)) (Real.exp (c * τ) * (c * 1)) τ at hd
  simpa [mul_comm] using hd

/-- Part (iii) of Theorem  (`main.tex:1908–1930`): exponential
trajectory contraction $\seminorm{x(t) - y(t)} \le e^{-ct} \seminorm{x(0) -
  y(0)}$ via `DiniDeriv`. -/
theorem ct_invariance_trajectory_bound {s : Seminorm ℝ (Fin n → ℝ)}
    {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)} {c : ℝ}
    (hinv : ∀ t : ℝ, 0 ≤ t → IsSubspaceInvariantOn (f t) (seminormKernel s) Set.univ)
    (hsemi : IsStronglySemicontractingCT s f Set.univ c)
    {x y : ℝ → Fin n → ℝ} (hx : IsCTSystemTrajectory f x) (hy : IsCTSystemTrajectory f y)
    {t : ℝ} (ht : 0 ≤ t) : s (x t - y t) ≤ Real.exp (-c * t) * s (x 0 - y 0) := by
  have hker : seminormKernel s ≠ ⊤ := hsemi.seminormKernel_ne_top ⟨0, trivial⟩
  let u : ℝ → ℝ := fun τ ↦ s (x τ - y τ); let g : ℝ → ℝ := fun τ ↦ Real.exp (c * τ) * u τ
  have hg_cont : ContinuousOn g (Set.Ici 0) :=
    (Real.continuous_exp.comp (continuous_const_mul c)).continuousOn.mul
      ((continuous_seminorm s).comp_continuousOn (hx.continuousOn.sub hy.continuousOn))
  have hdini : ∀ τ ∈ Set.Ici (0 : ℝ), 0 ≤ Real.upperRightDini (fun a ↦ -g a) τ := by
    intro τ hτ
    let z : ℝ → OrthSpace s := fun a ↦ toOrthSpace s (x a) - toOrthSpace s (y a)
    have hz_norm : (fun a ↦ ‖z a‖) = u := funext fun a ↦ by
      dsimp [z, u]; rw [← toOrthSpace_sub, norm_toOrthSpace]
    have hzd : HasDerivWithinAt z (perpFieldOrth s (f τ) (toOrthSpace s (x τ)) -
          perpFieldOrth s (f τ) (toOrthSpace s (y τ))) (Set.Ioi τ) τ :=
      ((ct_invariance_cascade hinv hx hτ).2.2.sub (ct_invariance_cascade hinv hy hτ).2.2).mono
        fun _ ha ↦ hτ.trans (le_of_lt ha)
    have hderiv_eq : perpFieldOrth s (f τ) (toOrthSpace s (x τ)) -
        perpFieldOrth s (f τ) (toOrthSpace s (y τ)) =
        toOrthSpace s (f τ ((toOrthSpace s (y τ)).val + (z τ).val) -
          f τ (toOrthSpace s (y τ)).val) + 0 := by
      rw [add_zero, show (toOrthSpace s (y τ)).val + (z τ).val = (toOrthSpace s (x τ)).val by
        dsimp [z]; rw [val_sub_orthSpace]; abel]
      exact OrthSpace.ext (by
        change orthProjMatrix _ *ᵥ f τ _ - orthProjMatrix _ *ᵥ f τ _ =
          orthProjMatrix _ *ᵥ (f τ _ - f τ _)
        rw [mulVec_sub])
    obtain ⟨L, hL_le, ψ, hψ_le, hψ_lim⟩ := coppel_dini_of_segment hker
      (fun w ↦ hsemi.2.1 τ hτ w trivial) (continuousOn_univ.mp (hsemi.2.2.1 τ hτ))
      (fun w ↦ hsemi.2.2.2 τ hτ w trivial) (toOrthSpace s (y τ)).val 0
      (by rw [← hderiv_eq]; exact hzd)
    rw [norm_zero, add_zero, congrFun hz_norm τ] at hψ_lim; rw [hz_norm] at hψ_le
    let ξ : ℝ → ℝ :=
      fun a ↦ Real.exp (c * a) * ψ a + slope (fun b ↦ Real.exp (c * b)) τ a * u τ
    have hξ_le : ∀ᶠ a in 𝓝[>] τ, slope g τ a ≤ ξ a := by
      filter_upwards [hψ_le, self_mem_nhdsWithin] with a ha (hτa : τ < a)
      have hpos : 0 < a - τ := sub_pos.mpr hτa
      have hslope : slope g τ a = Real.exp (c * a) * slope u τ a +
          slope (fun b ↦ Real.exp (c * b)) τ a * u τ := by
        simp only [slope_def_field, g]; field_simp [hpos.ne']; ring
      rw [hslope]; exact add_le_add (mul_le_mul_of_nonneg_left ha (Real.exp_pos (c * a)).le) le_rfl
    have hξ_lim : Tendsto ξ (𝓝[>] τ)
        (𝓝 (Real.exp (c * τ) * (L * u τ) + c * Real.exp (c * τ) * u τ)) :=
      (((hasDerivAt_exp_const_mul c τ).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds).mul hψ_lim).add (((hasDerivWithinAt_iff_tendsto_slope'
          (lt_irrefl τ)).mp (hasDerivAt_exp_const_mul c τ).hasDerivWithinAt).mul_const (u τ))
    have hM_nonpos : Real.exp (c * τ) * (L * u τ) + c * Real.exp (c * τ) * u τ ≤ 0 := by
      rw [show Real.exp (c * τ) * (L * u τ) + c * Real.exp (c * τ) * u τ =
        Real.exp (c * τ) * (L + c) * u τ by ring]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)) (apply_nonneg s _)
    have hle_lim := Filter.limsup_le_limsup (hξ_le.mono fun a ha ↦ EReal.coe_le_coe_iff.mpr ha)
    rw [(EReal.tendsto_coe.mpr hξ_lim).limsup_eq] at hle_lim; rw [Real.upperRightDini_neg]
    exact EReal.neg_nonneg.mpr ((Real.lowerRightDini_le_upperRightDini g τ).trans
      (hle_lim.trans (EReal.coe_nonpos.mpr hM_nonpos)))
  have hle_g : g t ≤ g 0 := neg_le_neg_iff.mp
    ((Real.monotoneOn_of_upperRightDini_nonneg_off_countable (convex_Ici 0) hg_cont.neg
      countable_empty (fun τ hτ ↦ hdini τ hτ.1)) (le_refl 0 : (0 : ℝ) ∈ Set.Ici 0) ht ht)
  dsimp [g, u] at hle_g; rw [mul_zero, Real.exp_zero, one_mul] at hle_g
  exact (mul_le_mul_of_nonneg_left hle_g (Real.exp_pos (-c * t)).le).trans_eq' (by
    rw [← mul_assoc, ← Real.exp_add, show -c * t + c * t = 0 by ring, Real.exp_zero, one_mul])

/-- Combined statement of Theorem  (`main.tex:1908–1930`). -/
theorem ct_semicontracting_invariance {s : Seminorm ℝ (Fin n → ℝ)}
    {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)} {c : ℝ}
    (hinv : ∀ t : ℝ, 0 ≤ t → IsSubspaceInvariantOn (f t) (seminormKernel s) Set.univ)
    (hsemi : IsStronglySemicontractingCT s f Set.univ c) :
    (∀ x : ℝ → Fin n → ℝ, IsCTSystemTrajectory f x → ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt (fun τ ↦ parProj (seminormKernel s) (x τ))
          (parField (seminormKernel s) (f t)
            (parProj (seminormKernel s) (x t) + perpProj (seminormKernel s) (x t)))
          (Set.Ici 0) t ∧
        HasDerivWithinAt (fun τ ↦ perpProj (seminormKernel s) (x τ))
          (perpField (seminormKernel s) (f t) (perpProj (seminormKernel s) (x t)))
          (Set.Ici 0) t) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ y : Fin n → ℝ,
        logSeminorm s (orthProjMatrix (seminormKernel s) * jacobianMatrix (f t) y) ≤ -c) ∧
      (∀ x y : ℝ → Fin n → ℝ, IsCTSystemTrajectory f x → IsCTSystemTrajectory f y →
        ∀ t : ℝ, 0 ≤ t → s (x t - y t) ≤ Real.exp (-c * t) * s (x 0 - y 0)) :=
  ⟨fun _ hx _ ht ↦ ⟨(ct_invariance_cascade hinv hx ht).1, (ct_invariance_cascade hinv hx ht).2.1⟩,
    fun t ht y ↦ (ct_invariance_perp_logSeminorm hsemi t ht).2 y,
    fun _ _ hx hy _ ht ↦ ct_invariance_trajectory_bound hinv hsemi hx hy ht⟩

/-- Part (i) of the continuous-time conservation theorem (`main.tex:1953–1979`): cascade
decomposition when `orthComplement (seminormKernel s)` is `f`-invariant. -/
theorem ct_conservation_cascade {s : Seminorm ℝ (Fin n → ℝ)}
    {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    (hinv : ∀ t : ℝ, 0 ≤ t →
      IsSubspaceInvariantOn (f t) (orthComplement (seminormKernel s)) Set.univ)
    {x : ℝ → Fin n → ℝ} (hx : IsCTSystemTrajectory f x) {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) :
    HasDerivWithinAt (fun τ ↦ parProj (seminormKernel s) (x τ))
        (parField (seminormKernel s) (f t) (parProj (seminormKernel s) (x t))) (Set.Ici 0) t ∧
      HasDerivWithinAt (fun τ ↦ perpProj (seminormKernel s) (x τ))
        (perpField (seminormKernel s) (f t)
          (parProj (seminormKernel s) (x t) + perpProj (seminormKernel s) (x t)))
        (Set.Ici 0) t := by
  let K := seminormKernel s
  let P_par := (Matrix.mulVecLin (1 - orthProjMatrix K)).toContinuousLinearMap
  let P_perp := (Matrix.mulVecLin (orthProjMatrix K)).toContinuousLinearMap
  have heq : (1 - orthProjMatrix K) *ᵥ f t (x t) = parField K (f t) (parProj K (x t)) := by
    have hzero : (1 - orthProjMatrix K) *ᵥ (f t (x t) - f t (parProj K (x t))) = 0 := by
      rw [← parProj_def, parProj_eq_zero_iff]
      simpa only [parProj_add_perpProj] using
        hinv t ht (parProj K (x t)) trivial (perpProj K (x t)) (perpProj_mem_orthComplement K (x t))
    rw [mulVec_sub, sub_eq_zero] at hzero; rw [hzero, parField_def]
  exact ⟨(P_par.hasFDerivAt.comp_hasDerivWithinAt t (hx t ht)).congr_deriv heq,
    (P_perp.hasFDerivAt.comp_hasDerivWithinAt t (hx t ht)).congr_deriv
      (by rw [parProj_add_perpProj, perpField_def]; rfl)⟩

/-- Part (ii) of the continuous-time conservation theorem (`main.tex:1953–1979`). -/
theorem ct_conservation_perp_logSeminorm {s : Seminorm ℝ (Fin n → ℝ)}
    {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)} {c : ℝ}
    (hsemi : IsStronglySemicontractingCT s f Set.univ c) (t : ℝ) (ht : 0 ≤ t)
    (x_par : Fin n → ℝ) :
    ∀ y : OrthSpace s,
      HasFDerivAt (perpFieldOrth s (fun z ↦ f t (x_par + z)))
        (projRestrictCLM s (jacobianMatrix (f t) (x_par + y.val))) y ∧
        logSeminorm s (orthProjMatrix (seminormKernel s) *
          jacobianMatrix (f t) (x_par + y.val)) ≤ -c := fun y ↦
  ⟨hasFDerivAt_perpFieldOrth_shift x_par (hsemi.2.1 t ht (x_par + y.val) trivial),
    (logSeminorm_proj_orthProjMatrix s _).symm ▸ hsemi.2.2.2 t ht (x_par + y.val) trivial⟩

/-- Part (iii) of the continuous-time conservation theorem (`main.tex:1953–1979`): Dini-derivative
ISS inequality $D^+ \seminorm{x(t) - y(t)} \le -c \seminorm{x(t) - y(t)} +
\ell d_{\mathcal{K}}(x_\parallel(t), y_\parallel(t))$. -/
theorem ct_conservation_dini_iss {s : Seminorm ℝ (Fin n → ℝ)}
    {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)} {c ℓ : ℝ}
    {dK : (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    (hsemi : IsStronglySemicontractingCT s f Set.univ c)
    (hLip : ∀ t : ℝ, 0 ≤ t → ∀ u ∈ seminormKernel s, ∀ v ∈ seminormKernel s,
      ∀ z ∈ orthComplement (seminormKernel s),
        s (perpField (seminormKernel s) (f t) (u + z) -
          perpField (seminormKernel s) (f t) (v + z)) ≤ ℓ * dK u v)
    {x y : ℝ → Fin n → ℝ} (hx : IsCTSystemTrajectory f x) (hy : IsCTSystemTrajectory f y)
    {t : ℝ} (ht : 0 ≤ t) :
    Real.upperRightDini (fun τ ↦ s (x τ - y τ)) t ≤
      ((-c * s (x t - y t) +
        ℓ * dK (parProj (seminormKernel s) (x t)) (parProj (seminormKernel s) (y t)) : ℝ) :
          EReal) := by
  let K := seminormKernel s; let z : ℝ → OrthSpace s := fun τ ↦ toOrthSpace s (x τ - y τ)
  have hz_norm : (fun τ ↦ ‖z τ‖) = fun τ ↦ s (x τ - y τ) := funext fun τ ↦ norm_toOrthSpace s _
  have hzd : HasDerivWithinAt z (toOrthSpace s (f t (x t) - f t (y t))) (Set.Ioi t) t :=
    (((toOrthSpaceCLM s).hasFDerivAt.comp_hasDerivWithinAt t ((hx t ht).sub (hy t ht))).mono
      fun _ ha ↦ ht.trans (le_of_lt ha))
  let x_par := parProj K (x t); let y_par := parProj K (y t); let x_perp := perpProj K (x t)
  let w_rem : OrthSpace s := toOrthSpace s (f t (x_par + x_perp) - f t (y_par + x_perp))
  have hderiv_eq : toOrthSpace s (f t (x t) - f t (y t)) =
      toOrthSpace s (f t (y t + (z t).val) - f t (y t)) + w_rem := by
    have hz_eq : (z t).val = x_perp - perpProj K (y t) := by
      dsimp [z, x_perp]; rw [val_toOrthSpace, perpProj_def, perpProj_def, perpProj_def, mulVec_sub]
    have hsum : y t + (z t).val = y_par + x_perp := by
      rw [← parProj_add_perpProj K (y t), hz_eq]
      change y_par + perpProj K (y t) + (x_perp - perpProj K (y t)) = _; abel
    rw [hsum]; apply OrthSpace.ext; dsimp [w_rem]
    rw [val_add_orthSpace, val_toOrthSpace, val_toOrthSpace, val_toOrthSpace, perpProj_def,
      perpProj_def, perpProj_def, ← mulVec_add, show x t = x_par + x_perp from
      (parProj_add_perpProj K (x t)).symm]
    congr 1; abel
  obtain ⟨L, hL_le, ψ, hψ_le, hψ_lim⟩ := coppel_dini_of_segment
    (hsemi.seminormKernel_ne_top ⟨0, trivial⟩) (fun w ↦ hsemi.2.1 t ht w trivial)
    (continuousOn_univ.mp (hsemi.2.2.1 t ht)) (fun w ↦ hsemi.2.2.2 t ht w trivial)
    (y t) w_rem (by rw [← hderiv_eq]; exact hzd)
  have hw_le : ‖w_rem‖ ≤ ℓ * dK x_par y_par := by
    dsimp [w_rem]; rw [norm_toOrthSpace, ← seminorm_orthProjMatrix_mulVec, mulVec_sub]
    exact hLip t ht x_par (parProj_mem K (x t)) y_par (parProj_mem K (y t))
      x_perp (perpProj_mem_orthComplement K (x t))
  have hle_lim := Filter.limsup_le_limsup (hψ_le.mono fun τ hτ ↦ EReal.coe_le_coe_iff.mpr hτ)
  rw [hz_norm, (EReal.tendsto_coe.mpr hψ_lim).limsup_eq] at hle_lim
  exact hle_lim.trans (EReal.coe_le_coe_iff.mpr (by
    rw [show ‖z t‖ = s (x t - y t) from norm_toOrthSpace s _]
    exact add_le_add (mul_le_mul_of_nonneg_right hL_le (apply_nonneg s _)) hw_le))

/-- Combined statement of the continuous-time conservation theorem (`main.tex:1953–1979`). -/
theorem ct_semicontracting_conservation {s : Seminorm ℝ (Fin n → ℝ)}
    {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)} {c ℓ : ℝ}
    {dK : (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    (hinv : ∀ t : ℝ, 0 ≤ t →
      IsSubspaceInvariantOn (f t) (orthComplement (seminormKernel s)) Set.univ)
    (hsemi : IsStronglySemicontractingCT s f Set.univ c)
    (hLip : ∀ t : ℝ, 0 ≤ t → ∀ u ∈ seminormKernel s, ∀ v ∈ seminormKernel s,
      ∀ z ∈ orthComplement (seminormKernel s),
        s (perpField (seminormKernel s) (f t) (u + z) -
          perpField (seminormKernel s) (f t) (v + z)) ≤ ℓ * dK u v) :
    (∀ x : ℝ → Fin n → ℝ, IsCTSystemTrajectory f x → ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt (fun τ ↦ parProj (seminormKernel s) (x τ))
          (parField (seminormKernel s) (f t) (parProj (seminormKernel s) (x t))) (Set.Ici 0) t ∧
        HasDerivWithinAt (fun τ ↦ perpProj (seminormKernel s) (x τ))
          (perpField (seminormKernel s) (f t)
            (parProj (seminormKernel s) (x t) + perpProj (seminormKernel s) (x t)))
          (Set.Ici 0) t) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ x_par ∈ seminormKernel s, ∀ y : OrthSpace s,
        logSeminorm s (orthProjMatrix (seminormKernel s) *
          jacobianMatrix (f t) (x_par + y.val)) ≤ -c) ∧
      (∀ x y : ℝ → Fin n → ℝ, IsCTSystemTrajectory f x → IsCTSystemTrajectory f y →
        ∀ t : ℝ, 0 ≤ t →
          Real.upperRightDini (fun τ ↦ s (x τ - y τ)) t ≤
            ((-c * s (x t - y t) +
              ℓ * dK (parProj (seminormKernel s) (x t)) (parProj (seminormKernel s) (y t)) :
                ℝ) : EReal)) :=
  ⟨fun _ hx _ ht ↦ ct_conservation_cascade hinv hx ht,
    fun t ht x_par _ y ↦ (ct_conservation_perp_logSeminorm hsemi t ht x_par y).2,
    fun _ _ hx hy _ ht ↦ ct_conservation_dini_iss hsemi hLip hx hy ht⟩

end ContinuousTimeTheorems

end OrthSpaceCalculus

end Papers.arxiv_2201_03103
