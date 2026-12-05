module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Nikolaev, "Borel Summability for
   Nonlinear Differential Systems on Characteristic Domains", arXiv:2201.04526 (v4),
   https://arxiv.org/abs/2201.04526. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2201_04526.FormalPerturbation
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Analysis.Calculus.Deriv.Matrix
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.ImplicitFunction
import TauCeti.RingTheory.Polynomial.SymmetricPower
import TauCeti.Topology.Algebra.Module.Matrix

/-!
# Normal Form and Local Holomorphic Diagonalization

Formalizes Section 1.3 (`project.tex:350-406`) of `arXiv:2201.04526v4`:

- Definition 6 (`IsNormalForm`, ): normal form systems with nonvanishing
  holomorphic diagonal eigenvalues `lam`, monotonicity (`IsNormalForm.mono`), and regularity
  (`IsNormalForm.isRegularPoint`).
- Gauge transformation (`normalFormTransformAn`, `normalFormTransformSer`,
  `normalFormGaugeLift`, `normalFormGaugeDescend`) and exact/formal ODE correspondence
  (`normalFormTransform_exact_iff`, `normalFormTransform_isFormalSolution_iff`,
  `normalFormTransform_isFormalSolution_descend_iff`).
- Lemma 1 (`lemma1_normalForm_reduction`, , `project.tex:374-397`):
  reduction of a regular system to normal form on `U₀ ×ˢ S ×ˢ Metric.ball 0 r_y`, together with
  preservation of holomorphic extension across `ℏ = 0`
  (`normalFormTransformAn_holomorphic_across_zero`, `project.tex:171, 403`).
- Local holomorphic diagonalization (`exists_local_holomorphic_matrix_diagonalization`,
  `exists_local_holomorphic_diagonalization`, `project.tex:398, 405`) near a regular point
  where `J(x₀)` has `N` distinct eigenvalues.
- Concrete `N = 2` non-vacuity witness with proper open target domain `Y ≠ Set.univ`.
-/

public section

open Filter Metric Set Topology
open scoped BigOperators Complex Matrix.Norms.Elementwise

namespace Papers.arxiv_2201_04526

section MatrixAndAnalysisHelpers

private noncomputable def matrixOfCLE {N : ℕ} :
    (Fin N → Fin N → ℂ) ≃L[ℂ] Matrix (Fin N) (Fin N) ℂ :=
  let e := (Matrix.ofLinearEquiv ℂ : (Fin N → Fin N → ℂ) ≃ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ)
  let toCLM := e.toLinearMap.mkContinuous 1 fun f ↦ by rw [one_mul, Matrix.norm_def]; rfl
  let invCLM := e.symm.toLinearMap.mkContinuous 1 fun A ↦ by rw [one_mul, Matrix.norm_def]; rfl
  { toLinearMap := toCLM.toLinearMap, invFun := invCLM, left_inv _ := rfl, right_inv _ := rfl,
    continuous_toFun := toCLM.continuous, continuous_invFun := invCLM.continuous }

private lemma matrix_topologicalSpace_eq {N : ℕ} :
    (instTopologicalSpaceMatrix : TopologicalSpace (Matrix (Fin N) (Fin N) ℂ)) =
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace := by
  refine TopologicalSpace.ext (funext fun s ↦ propext ?_)
  have h := (matrixOfCLE (N := N)).toHomeomorph.isOpen_image (s := s)
  rw [show (matrixOfCLE (N := N)).toHomeomorph '' s = s from Set.image_id' s] at h
  exact h.symm

private lemma hasDerivAt_matrix_deriv {N : ℕ} {P : ℂ → Matrix (Fin N) (Fin N) ℂ} {x : ℂ}
    (hP : DifferentiableAt ℂ P x) : HasDerivAt P (deriv P x) x := by
  have h : deriv P x = @deriv ℂ _ (Matrix (Fin N) (Fin N) ℂ) _ _
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace P x :=
    congrArg (fun τ ↦ @deriv ℂ _ (Matrix (Fin N) (Fin N) ℂ) _ _ τ P x) matrix_topologicalSpace_eq
  rw [h]; exact hP.hasDerivAt

private noncomputable def matrixEntryCLM {N : ℕ} (i j : Fin N) :
    Matrix (Fin N) (Fin N) ℂ →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj (R := ℂ) j).comp
    ((ContinuousLinearMap.proj (R := ℂ) i).comp matrixOfCLE.symm.toContinuousLinearMap)

/-- Entrywise characterization of `DifferentiableOn` for matrix-valued maps. -/
theorem differentiableOn_matrix_iff {N : ℕ} {U : Set ℂ}
    {P : ℂ → Matrix (Fin N) (Fin N) ℂ} :
    DifferentiableOn ℂ P U ↔ ∀ i j, DifferentiableOn ℂ (fun x ↦ P x i j) U :=
  ⟨fun hP i j ↦ (differentiableOn_pi.mp ((differentiableOn_pi.mp
      (matrixOfCLE.symm.differentiable.comp_differentiableOn hP)) i)) j,
    fun hij ↦ by
      have hcomp := differentiableOn_pi.mpr fun i ↦ differentiableOn_pi.mpr fun j ↦ hij i j
      convert (show (⇑(matrixOfCLE (N := N)) ∘ fun x i j ↦ P x i j) = P from rfl) ▸
        matrixOfCLE.differentiable.comp_differentiableOn hcomp
      exact matrix_topologicalSpace_eq⟩

/-- Entrywise characterization of `DifferentiableAt` for matrix-valued maps. -/
theorem differentiableAt_matrix_iff {N : ℕ} {x : ℂ}
    {P : ℂ → Matrix (Fin N) (Fin N) ℂ} :
    DifferentiableAt ℂ P x ↔ ∀ i j, DifferentiableAt ℂ (fun z ↦ P z i j) x :=
  ⟨fun hP i j ↦ (differentiableAt_pi.mp ((differentiableAt_pi.mp
      (matrixOfCLE.symm.differentiableAt.comp x hP)) i)) j,
    fun hij ↦ by
      have hcomp := differentiableAt_pi.mpr fun i ↦ differentiableAt_pi.mpr fun j ↦ hij i j
      convert (show (⇑(matrixOfCLE (N := N)) ∘ fun z i j ↦ P z i j) = P from rfl) ▸
        matrixOfCLE.differentiableAt.comp x hcomp
      exact matrix_topologicalSpace_eq⟩

/-- Entrywise formula for the derivative of a differentiable matrix-valued function. -/
theorem deriv_matrix_apply {N : ℕ} {P : ℂ → Matrix (Fin N) (Fin N) ℂ} {x : ℂ}
    (hP : DifferentiableAt ℂ P x) (i j : Fin N) :
    deriv P x i j = deriv (fun z ↦ P z i j) x :=
  ((matrixEntryCLM i j).hasFDerivAt.comp_hasDerivAt x hP.hasDerivAt).deriv.symm

private theorem hasDerivAt_matrix_mulVec {N : ℕ}
    {P : ℂ → Matrix (Fin N) (Fin N) ℂ} {P' : Matrix (Fin N) (Fin N) ℂ}
    {v : ℂ → Fin N → ℂ} {v' : Fin N → ℂ} {x : ℂ}
    (hP : HasDerivAt P P' x) (hv : HasDerivAt v v' x) :
    HasDerivAt (fun z ↦ (P z).mulVec (v z)) (P'.mulVec (v x) + (P x).mulVec v') x := by
  have hsum (i : Fin N) : HasDerivAt (fun z ↦ ∑ j : Fin N, P z i j * v z j)
      (∑ j : Fin N, (P' i j * v x j + P x i j * v' j)) x := HasDerivAt.fun_sum fun j _ ↦
    ((matrixEntryCLM i j).hasFDerivAt.comp_hasDerivAt x hP).mul
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N ↦ ℂ) j).hasFDerivAt.comp_hasDerivAt
        x hv)
  rw [hasDerivAt_iff_hasFDerivAt]
  refine (hasFDerivAt_pi.mpr fun i ↦ (hsum i).hasFDerivAt).congr_fderiv ?_
  ext i; simp [Matrix.mulVec, dotProduct, Finset.sum_add_distrib]

private theorem differentiableOn_matrix_det {N : ℕ} {U : Set ℂ}
    {P : ℂ → Matrix (Fin N) (Fin N) ℂ} (hP : DifferentiableOn ℂ P U) :
    DifferentiableOn ℂ (fun x ↦ (P x).det) U := by
  have hij := differentiableOn_matrix_iff.mp hP
  simp_rw [Matrix.det_apply']
  exact DifferentiableOn.fun_sum fun σ _ ↦ by simpa [Units.smul_def, zsmul_eq_mul] using
    (DifferentiableOn.fun_finsetProd fun i _ ↦ hij (σ i) i).const_mul ((Equiv.Perm.sign σ : ℤ) : ℂ)

private theorem differentiableOn_matrix_inv {N : ℕ} {U : Set ℂ}
    {P : ℂ → Matrix (Fin N) (Fin N) ℂ} (hP : DifferentiableOn ℂ P U)
    (hunit : ∀ x ∈ U, IsUnit (P x)) : DifferentiableOn ℂ (fun x ↦ (P x)⁻¹) U := by
  have hij := differentiableOn_matrix_iff.mp hP
  refine differentiableOn_matrix_iff.mpr fun i j ↦ ?_
  have hdet_ne (x : ℂ) (hx : x ∈ U) :=
    (Matrix.isUnit_iff_isUnit_det (P x) |>.mp (hunit x hx)).ne_zero
  have hadj : DifferentiableOn ℂ (fun x ↦ (P x).adjugate i j) U := by
    simp_rw [Matrix.adjugate_apply]
    refine differentiableOn_matrix_det (differentiableOn_matrix_iff.mpr fun r s ↦ ?_)
    by_cases hr : r = j
    · subst hr; simp [Matrix.updateRow_self, differentiableOn_const]
    · simpa [Matrix.updateRow_ne hr] using hij r s
  exact (((differentiableOn_matrix_det hP).inv hdet_ne).mul hadj).congr fun x hx ↦ by
    simp [Matrix.nonsing_inv_apply (P x) (Matrix.isUnit_iff_isUnit_det (P x) |>.mp (hunit x hx)),
      Units.val_inv_eq_inv_val]

private theorem exists_norm_bound_matrix_of_isCompact {N : ℕ} {K : Set ℂ} (hK : IsCompact K)
    {P : ℂ → Matrix (Fin N) (Fin N) ℂ} (hP : ContinuousOn P K) :
    ∃ M > (0 : ℝ), ∀ x ∈ K, ∀ v : Fin N → ℂ, ‖(P x).mulVec v‖ ≤ M * ‖v‖ := by
  have hP' : @ContinuousOn ℂ (Matrix (Fin N) (Fin N) ℂ) _
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace P K := by
    convert hP; exact matrix_topologicalSpace_eq.symm
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hP'
  refine ⟨((N : ℝ) + 1) * max B 1, by positivity, fun x hx v ↦ ?_⟩
  rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro i; simp only [Matrix.mulVec, dotProduct]
  calc ‖∑ j : Fin N, P x i j * v j‖ ≤ ∑ j : Fin N, ‖P x i j * v j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin N, max B 1 * ‖v‖ := Finset.sum_le_sum fun j _ ↦ by
        rw [norm_mul]; exact mul_le_mul ((Matrix.norm_apply_le_norm (P x)).trans
          ((hB x hx).trans (le_max_left _ _))) (norm_le_pi_norm v j) (norm_nonneg _) (by positivity)
    _ = (N : ℝ) * max B 1 * ‖v‖ := by simp [mul_assoc]
    _ ≤ ((N : ℝ) + 1) * max B 1 * ‖v‖ := by gcongr; linarith

private theorem exists_thickening_ball_of_compact_image {E : Type*} [NormedAddCommGroup E]
    {K : Set ℂ} (hK : IsCompact K) {Y : Set E} (hY : IsOpen Y)
    {f : ℂ → E} (hf : ContinuousOn f K) (hmem : ∀ x ∈ K, f x ∈ Y) :
    ∃ r > (0 : ℝ), ∀ x ∈ K, ∀ w : E, ‖w‖ < r → f x + w ∈ Y := by
  obtain ⟨r, hr, hthick⟩ := (hK.image_of_continuousOn hf).exists_thickening_subset_open hY
    (by rintro _ ⟨x, hx, rfl⟩; exact hmem x hx)
  exact ⟨r, hr, fun x hx w hw ↦
    hthick (Metric.mem_thickening_iff.mpr ⟨f x, ⟨x, hx, rfl⟩, by simpa [dist_eq_norm] using hw⟩)⟩

private theorem isInvertible_diagonal_clm {N : ℕ} {c : Fin N → ℂ} (hc : ∀ i, c i ≠ 0) :
    (ContinuousLinearMap.pi fun i : Fin N ↦
      c i • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N ↦ ℂ) i).IsInvertible :=
  ⟨{ toFun := fun v i ↦ c i * v i, invFun := fun v i ↦ (c i)⁻¹ * v i,
     left_inv := fun v ↦ by ext i; simp [hc i], right_inv := fun v ↦ by ext i; simp [hc i],
     map_add' := fun u v ↦ by ext i; simp [mul_add], map_smul' := fun a v ↦ by ext i; simp; ring,
     continuous_toFun := continuous_pi fun i ↦ continuous_const.mul (continuous_apply i),
     continuous_invFun := continuous_pi fun i ↦ continuous_const.mul (continuous_apply i) },
    by ext v i; simp⟩

private lemma clm_iteratedDeriv_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (L : E →L[ℂ] F) {g : ℂ → E} {x : ℂ} {n : ℕ} (hg : ContDiffAt ℂ n g x) :
    iteratedDeriv n (L ∘ g) x = L (iteratedDeriv n g x) := by
  rw [iteratedDeriv_eq_iteratedFDeriv, L.iteratedFDeriv_comp_left hg le_rfl]
  simp [iteratedDeriv_eq_iteratedFDeriv]

private lemma iteratedDeriv_poly_sum_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (v : ℕ → E) (m : ℕ) :
    iteratedDeriv m (fun h : ℂ ↦ ∑ j ∈ Finset.range (m + 1), h ^ j • v j) 0 =
      (m.factorial : ℂ) • v m := by
  rw [iteratedDeriv_fun_sum fun j _ ↦
      ((analyticAt_id.pow j).smul analyticAt_const).contDiffAt.of_le le_top,
    Finset.sum_congr rfl fun j hj ↦ ?_, Finset.sum_ite_eq' (Finset.range (m + 1)) m,
    ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) h)]
  rw [iteratedDeriv_smul_const ((analyticAt_id.pow j).contDiffAt.of_le le_top), iteratedDeriv_pow]
  split_ifs with hjm
  · subst hjm; rw [Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one]
  · have hjlt : j < m := by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); omega
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr hjlt, Nat.cast_zero, zero_mul, zero_smul]

end MatrixAndAnalysisHelpers

section NormalFormDef

/-- **Normal form** (Definition 6, ): a system is in normal form on
`X ×ˢ Y` with eigenvalues `lam : Fin N → ℂ → ℂ` if `0 ∈ Y`, each `lam i` is holomorphic and
nonvanishing on `X`, `F 0 (x, 0) = 0` on `X`, and `∂_y F 0 (x, 0) = diag (lam 0 x, ...,
lam (N-1) x)` for every `x ∈ X`. -/
@[expose]
def IsNormalForm {N : ℕ} (X : Set ℂ) (Y : Set (Fin N → ℂ))
    (F : ℕ → ℂ × (Fin N → ℂ) → (Fin N → ℂ)) (lam : Fin N → ℂ → ℂ) : Prop :=
  (0 : Fin N → ℂ) ∈ Y ∧
    (∀ i, DifferentiableOn ℂ (lam i) X ∧ ∀ x ∈ X, lam i x ≠ 0) ∧
    (∀ x ∈ X, F 0 (x, 0) = 0) ∧
    ∀ x ∈ X, ∀ v : Fin N → ℂ, ∀ i : Fin N,
      fderiv ℂ (fun y ↦ F 0 (x, y)) 0 v i = lam i x * v i

/-- Characterization of `IsNormalForm`. -/
theorem isNormalForm_iff {N : ℕ} {X : Set ℂ} {Y : Set (Fin N → ℂ)}
    {F : ℕ → ℂ × (Fin N → ℂ) → (Fin N → ℂ)} {lam : Fin N → ℂ → ℂ} :
    IsNormalForm X Y F lam ↔ (0 : Fin N → ℂ) ∈ Y ∧
      (∀ i, DifferentiableOn ℂ (lam i) X ∧ ∀ x ∈ X, lam i x ≠ 0) ∧ (∀ x ∈ X, F 0 (x, 0) = 0) ∧
      ∀ x ∈ X, ∀ v : Fin N → ℂ, ∀ i : Fin N,
        fderiv ℂ (fun y ↦ F 0 (x, y)) 0 v i = lam i x * v i := Iff.rfl

/-- Restricting a normal form system to a subset `X' ⊆ X` and an open/arbitrary target `Y'`
containing `0`. -/
theorem IsNormalForm.mono {N : ℕ} {X X' : Set ℂ} {Y Y' : Set (Fin N → ℂ)}
    {F : ℕ → ℂ × (Fin N → ℂ) → (Fin N → ℂ)} {lam : Fin N → ℂ → ℂ}
    (h : IsNormalForm X Y F lam) (hX' : X' ⊆ X) (h0Y' : (0 : Fin N → ℂ) ∈ Y') :
    IsNormalForm X' Y' F lam :=
  ⟨h0Y', fun i ↦ ⟨(h.2.1 i).1.mono hX', fun x hx ↦ (h.2.1 i).2 x (hX' hx)⟩,
    fun x hx ↦ h.2.2.1 x (hX' hx), fun x hx v i ↦ h.2.2.2 x (hX' hx) v i⟩

/-- Every `(x, 0)` with `x ∈ X` is a regular point of a normal form system. -/
theorem IsNormalForm.isRegularPoint {N : ℕ} {X : Set ℂ} {Y : Set (Fin N → ℂ)}
    {F : ℕ → ℂ × (Fin N → ℂ) → (Fin N → ℂ)} {lam : Fin N → ℂ → ℂ}
    (h : IsNormalForm X Y F lam) {x : ℂ} (hx : x ∈ X) : IsRegularPoint X Y F x 0 := by
  refine ⟨hx, h.1, h.2.2.1 x hx, ?_⟩
  rw [show fderiv ℂ (fun y ↦ F 0 (x, y)) 0 = ContinuousLinearMap.pi fun i : Fin N ↦
      lam i x • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N ↦ ℂ) i from by
    ext v i; simp [h.2.2.2 x hx v i]]
  exact isInvertible_diagonal_clm fun i ↦ (h.2.1 i).2 x hx

end NormalFormDef

section Lemma1Reduction

/-- Analytic right-hand side `F̃_an` obtained by the normal-form gauge transformation
`f = f₀ + P f̃`:
`F̃(x, ℏ, y) = P(x)⁻¹ F(x, ℏ, f₀(x) + P(x) y) - ℏ P(x)⁻¹ (∂_x f₀(x)) - ℏ P(x)⁻¹ (∂_x P(x)) y`. -/
noncomputable def normalFormTransformAn {N : ℕ}
    (F_an : ℂ × ℂ × (Fin N → ℂ) → (Fin N → ℂ))
    (f₀ : ℂ → (Fin N → ℂ)) (P : ℂ → Matrix (Fin N) (Fin N) ℂ) :
    ℂ × ℂ × (Fin N → ℂ) → (Fin N → ℂ) :=
  fun p ↦
    (P p.1)⁻¹.mulVec (F_an (p.1, p.2.1, f₀ p.1 + (P p.1).mulVec p.2.2)) -
      p.2.1 • ((P p.1)⁻¹.mulVec (deriv f₀ p.1)) -
      p.2.1 • ((P p.1)⁻¹.mulVec ((deriv P p.1).mulVec p.2.2))

/-- Definitional unfolding of `normalFormTransformAn`. -/
theorem normalFormTransformAn_def {N : ℕ} (F_an : ℂ × ℂ × (Fin N → ℂ) → (Fin N → ℂ))
    (f₀ : ℂ → (Fin N → ℂ)) (P : ℂ → Matrix (Fin N) (Fin N) ℂ) :
    normalFormTransformAn F_an f₀ P = fun p ↦
      (P p.1)⁻¹.mulVec (F_an (p.1, p.2.1, f₀ p.1 + (P p.1).mulVec p.2.2)) -
        p.2.1 • ((P p.1)⁻¹.mulVec (deriv f₀ p.1)) -
        p.2.1 • ((P p.1)⁻¹.mulVec ((deriv P p.1).mulVec p.2.2)) := by rfl

/-- Evaluation formula for `normalFormTransformAn`. -/
@[simp, grind =]
theorem normalFormTransformAn_apply {N : ℕ} (F_an : ℂ × ℂ × (Fin N → ℂ) → (Fin N → ℂ))
    (f₀ : ℂ → (Fin N → ℂ)) (P : ℂ → Matrix (Fin N) (Fin N) ℂ) (p : ℂ × ℂ × (Fin N → ℂ)) :
    normalFormTransformAn F_an f₀ P p =
      (P p.1)⁻¹.mulVec (F_an (p.1, p.2.1, f₀ p.1 + (P p.1).mulVec p.2.2)) -
        p.2.1 • ((P p.1)⁻¹.mulVec (deriv f₀ p.1)) -
        p.2.1 • ((P p.1)⁻¹.mulVec ((deriv P p.1).mulVec p.2.2)) := by rfl

/-- Formal series coefficients `F̃_k` for the normal-form gauge transformation
`f = f₀ + P f̃`. -/
noncomputable def normalFormTransformSer {N : ℕ}
    (F : ℕ → ℂ × (Fin N → ℂ) → (Fin N → ℂ))
    (f₀ : ℂ → (Fin N → ℂ)) (P : ℂ → Matrix (Fin N) (Fin N) ℂ) :
    ℕ → ℂ × (Fin N → ℂ) → (Fin N → ℂ)
  | 0 => fun p ↦ (P p.1)⁻¹.mulVec (F 0 (p.1, f₀ p.1 + (P p.1).mulVec p.2))
  | 1 => fun p ↦ (P p.1)⁻¹.mulVec (F 1 (p.1, f₀ p.1 + (P p.1).mulVec p.2)) -
      (P p.1)⁻¹.mulVec (deriv f₀ p.1) - (P p.1)⁻¹.mulVec ((deriv P p.1).mulVec p.2)
  | k + 2 => fun p ↦ (P p.1)⁻¹.mulVec (F (k + 2) (p.1, f₀ p.1 + (P p.1).mulVec p.2))

@[simp, grind =]
theorem normalFormTransformSer_zero {N : ℕ} (F : ℕ → ℂ × (Fin N → ℂ) → (Fin N → ℂ))
    (f₀ : ℂ → Fin N → ℂ) (P : ℂ → Matrix (Fin N) (Fin N) ℂ) (p : ℂ × (Fin N → ℂ)) :
    normalFormTransformSer F f₀ P 0 p =
      (P p.1)⁻¹.mulVec (F 0 (p.1, f₀ p.1 + (P p.1).mulVec p.2)) := by rfl

@[simp, grind =]
theorem normalFormTransformSer_one {N : ℕ} (F : ℕ → ℂ × (Fin N → ℂ) → (Fin N → ℂ))
    (f₀ : ℂ → Fin N → ℂ) (P : ℂ → Matrix (Fin N) (Fin N) ℂ) (p : ℂ × (Fin N → ℂ)) :
    normalFormTransformSer F f₀ P 1 p =
      (P p.1)⁻¹.mulVec (F 1 (p.1, f₀ p.1 + (P p.1).mulVec p.2)) -
        (P p.1)⁻¹.mulVec (deriv f₀ p.1) - (P p.1)⁻¹.mulVec ((deriv P p.1).mulVec p.2) := by rfl

@[simp, grind =]
theorem normalFormTransformSer_add_two {N : ℕ} (F : ℕ → ℂ × (Fin N → ℂ) → (Fin N → ℂ))
    (f₀ : ℂ → Fin N → ℂ) (P : ℂ → Matrix (Fin N) (Fin N) ℂ) (k : ℕ) (p : ℂ × (Fin N → ℂ)) :
    normalFormTransformSer F f₀ P (k + 2) p =
      (P p.1)⁻¹.mulVec (F (k + 2) (p.1, f₀ p.1 + (P p.1).mulVec p.2)) := by rfl

/-- Lift a formal series `f_tilde` under the gauge change `f = f₀ + P f̃`. -/
noncomputable def normalFormGaugeLift {N : ℕ} (f₀ : ℂ → Fin N → ℂ)
    (P : ℂ → Matrix (Fin N) (Fin N) ℂ) (f_tilde : ℕ → ℂ → Fin N → ℂ) : ℕ → ℂ → Fin N → ℂ
  | 0 => fun x ↦ f₀ x + (P x).mulVec (f_tilde 0 x)
  | n + 1 => fun x ↦ (P x).mulVec (f_tilde (n + 1) x)

@[simp, grind =]
theorem normalFormGaugeLift_zero {N : ℕ} (f₀ : ℂ → Fin N → ℂ) (P : ℂ → Matrix (Fin N) (Fin N) ℂ)
    (f_tilde : ℕ → ℂ → Fin N → ℂ) (x : ℂ) :
    normalFormGaugeLift f₀ P f_tilde 0 x = f₀ x + (P x).mulVec (f_tilde 0 x) := by rfl

@[simp, grind =]
theorem normalFormGaugeLift_succ {N : ℕ} (f₀ : ℂ → Fin N → ℂ) (P : ℂ → Matrix (Fin N) (Fin N) ℂ)
    (f_tilde : ℕ → ℂ → Fin N → ℂ) (n : ℕ) (x : ℂ) :
    normalFormGaugeLift f₀ P f_tilde (n + 1) x = (P x).mulVec (f_tilde (n + 1) x) := by rfl

/-- Descend a formal series `f` under the inverse gauge change `f̃ = P⁻¹ (f - f₀)`. -/
noncomputable def normalFormGaugeDescend {N : ℕ} (f₀ : ℂ → Fin N → ℂ)
    (P : ℂ → Matrix (Fin N) (Fin N) ℂ) (f : ℕ → ℂ → Fin N → ℂ) : ℕ → ℂ → Fin N → ℂ
  | 0 => fun x ↦ (P x)⁻¹.mulVec (f 0 x - f₀ x)
  | n + 1 => fun x ↦ (P x)⁻¹.mulVec (f (n + 1) x)

@[simp, grind =]
theorem normalFormGaugeDescend_zero {N : ℕ} (f₀ : ℂ → Fin N → ℂ)
    (P : ℂ → Matrix (Fin N) (Fin N) ℂ) (f : ℕ → ℂ → Fin N → ℂ) (x : ℂ) :
    normalFormGaugeDescend f₀ P f 0 x = (P x)⁻¹.mulVec (f 0 x - f₀ x) := by rfl

@[simp, grind =]
theorem normalFormGaugeDescend_succ {N : ℕ} (f₀ : ℂ → Fin N → ℂ)
    (P : ℂ → Matrix (Fin N) (Fin N) ℂ) (f : ℕ → ℂ → Fin N → ℂ) (n : ℕ) (x : ℂ) :
    normalFormGaugeDescend f₀ P f (n + 1) x = (P x)⁻¹.mulVec (f (n + 1) x) := by rfl

theorem normalFormGaugeLift_descend {N : ℕ} {f₀ : ℂ → Fin N → ℂ} {P : ℂ → Matrix (Fin N) (Fin N) ℂ}
    {f : ℕ → ℂ → Fin N → ℂ} {x : ℂ} (hunit : IsUnit (P x)) (n : ℕ) :
    normalFormGaugeLift f₀ P (normalFormGaugeDescend f₀ P f) n x = f n x := by
  cases n <;> simp [Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv (P x) (Matrix.isUnit_iff_isUnit_det (P x) |>.mp hunit)]

theorem normalFormGaugeDescend_lift {N : ℕ} {f₀ : ℂ → Fin N → ℂ}
    {P : ℂ → Matrix (Fin N) (Fin N) ℂ} {f_tilde : ℕ → ℂ → Fin N → ℂ} {x : ℂ}
    (hunit : IsUnit (P x)) (n : ℕ) :
    normalFormGaugeDescend f₀ P (normalFormGaugeLift f₀ P f_tilde) n x = f_tilde n x := by
  cases n <;> simp [Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul (P x) (Matrix.isUnit_iff_isUnit_det (P x) |>.mp hunit)]

/-- Exact ODE correspondence for the gauge transformation `f = f₀ + P f̃`:
at any point `x ∈ U` where `f₀` and `P` are holomorphic with `IsUnit (P x)` and `h ≠ 0`,
`f_tilde (·, h)` solves `ℏ ∂_x f̃ = F̃(x, ℏ, f̃)` at `x` iff `f = f₀ + P f̃` solves
`ℏ ∂_x f = F(x, ℏ, f)` at `x`. -/
theorem normalFormTransform_exact_iff {N : ℕ} {U : Set ℂ} (hU : IsOpen U)
    {F_an : ℂ × ℂ × (Fin N → ℂ) → (Fin N → ℂ)}
    {f₀ : ℂ → (Fin N → ℂ)} {P : ℂ → Matrix (Fin N) (Fin N) ℂ}
    (hf₀ : DifferentiableOn ℂ f₀ U) (hP : DifferentiableOn ℂ P U) (hP_unit : ∀ x ∈ U, IsUnit (P x))
    {f_tilde : ℂ → Fin N → ℂ} {x h : ℂ} (hx : x ∈ U) (hft : DifferentiableAt ℂ f_tilde x) :
    h • deriv (fun z ↦ f₀ z + (P z).mulVec (f_tilde z)) x =
        F_an (x, h, f₀ x + (P x).mulVec (f_tilde x)) ↔
      h • deriv f_tilde x = normalFormTransformAn F_an f₀ P (x, h, f_tilde x) := by
  have hprod : HasDerivAt (fun z ↦ f₀ z + (P z).mulVec (f_tilde z)) _ x :=
    (hf₀.differentiableAt (hU.mem_nhds hx)).hasDerivAt.add
      (hasDerivAt_matrix_mulVec (hasDerivAt_matrix_deriv (hP.differentiableAt (hU.mem_nhds hx)))
        hft.hasDerivAt)
  have hdet := Matrix.isUnit_iff_isUnit_det (P x) |>.mp (hP_unit x hx)
  have hmulL : (P x)⁻¹ * P x = 1 := Matrix.nonsing_inv_mul (P x) hdet
  have hmulR : P x * (P x)⁻¹ = 1 := Matrix.mul_nonsing_inv (P x) hdet
  rw [hprod.deriv]; refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have hinv := congrArg (P x)⁻¹.mulVec heq
    simp only [Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_mulVec, hmulL,
      Matrix.one_mulVec] at hinv
    rw [normalFormTransformAn_apply, ← hinv]
    simp only [Matrix.mulVec_mulVec, smul_add]
    ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  · have hfwd := congrArg (P x).mulVec heq
    simp only [normalFormTransformAn_apply, Matrix.mulVec_sub, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hmulR, Matrix.one_mul, Matrix.one_mulVec] at hfwd
    rw [smul_add, smul_add, hfwd]
    ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

private theorem normalFormTransformSer_formalComposeCoeff {N : ℕ} {X U : Set ℂ}
    {Y : Set (Fin N → ℂ)} (hX : IsOpen X) (hY : IsOpen Y) (hsub : U ⊆ X)
    {F : ℕ → ℂ × (Fin N → ℂ) → (Fin N → ℂ)} (hF : ∀ k, DifferentiableOn ℂ (F k) (X ×ˢ Y))
    {f₀ : ℂ → (Fin N → ℂ)} {P : ℂ → Matrix (Fin N) (Fin N) ℂ}
    (f_tilde : ℕ → ℂ → Fin N → ℂ) (n : ℕ) {x : ℂ} (hx : x ∈ U)
    (hft0 : ∀ x ∈ U, f₀ x + (P x).mulVec (f_tilde 0 x) ∈ Y) :
    formalComposeCoeff (normalFormTransformSer F f₀ P) f_tilde n x =
      (P x)⁻¹.mulVec (formalComposeCoeff F (normalFormGaugeLift f₀ P f_tilde) n x) -
        (if n = 1 then
          (P x)⁻¹.mulVec (deriv f₀ x) + (P x)⁻¹.mulVec ((deriv P x).mulVec (f_tilde 0 x))
        else if 2 ≤ n then
          (P x)⁻¹.mulVec ((deriv P x).mulVec (f_tilde (n - 1) x))
        else 0) := by
  let invCLM : (Fin N → ℂ) →L[ℂ] (Fin N → ℂ) := (P x)⁻¹.mulVecCLM
  have hpoly_eq (d : ℕ) (h : ℂ) :
      f₀ x + (P x).mulVec (∑ j ∈ Finset.range (d + 1), h ^ j • f_tilde j x) =
        ∑ j ∈ Finset.range (d + 1), h ^ j • normalFormGaugeLift f₀ P f_tilde j x := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [pow_zero, one_smul, normalFormGaugeLift_zero, normalFormGaugeLift_succ,
      Matrix.mulVec_add, Matrix.mulVec_sum]
    rw [Finset.sum_congr rfl fun j _ ↦
      Matrix.mulVec_smul (P x) (h ^ (j + 1)) (f_tilde (j + 1) x)]; abel
  have hcomp_cd (k d : ℕ) : ContDiffAt ℂ d (fun h : ℂ ↦
      F k (x, ∑ j ∈ Finset.range (d + 1), h ^ j • normalFormGaugeLift f₀ P f_tilde j x)) 0 := by
    let q : ℂ → Fin N → ℂ :=
      fun h ↦ ∑ j ∈ Finset.range (d + 1), h ^ j • normalFormGaugeLift f₀ P f_tilde j x
    have hq0 : q 0 = f₀ x + (P x).mulVec (f_tilde 0 x) := by simp [q, Finset.sum_range_succ']
    have hq_an : AnalyticAt ℂ q 0 := Finset.analyticAt_fun_sum _ fun j _ ↦
      (analyticAt_id.pow j).smul analyticAt_const
    exact (((hF k).analyticAt_of_finiteDimensional
        ((hX.prod hY).mem_nhds ⟨hsub hx, hq0.symm ▸ hft0 x hx⟩)).comp_of_eq
      (analyticAt_const.prod hq_an) rfl).contDiffAt.of_le le_top
  have hcomp_lin (k d : ℕ) :
      iteratedDeriv d (fun h : ℂ ↦ (P x)⁻¹.mulVec (F k (x, f₀ x + (P x).mulVec
            (∑ j ∈ Finset.range (d + 1), h ^ j • f_tilde j x)))) 0 =
        (P x)⁻¹.mulVec (iteratedDeriv d (fun h : ℂ ↦ F k (x,
          ∑ j ∈ Finset.range (d + 1), h ^ j • normalFormGaugeLift f₀ P f_tilde j x)) 0) := by
    rw [show (fun h : ℂ ↦ (P x)⁻¹.mulVec (F k (x, f₀ x + (P x).mulVec
          (∑ j ∈ Finset.range (d + 1), h ^ j • f_tilde j x)))) = invCLM ∘ fun h : ℂ ↦
          F k (x, ∑ j ∈ Finset.range (d + 1), h ^ j • normalFormGaugeLift f₀ P f_tilde j x) by
        ext h i; simp [invCLM, hpoly_eq d h],
      clm_iteratedDeriv_comp invCLM (hcomp_cd k d), Matrix.mulVecCLM_apply]
  cases n with
  | zero => simp [formalComposeCoeff_zero, normalFormTransformSer_zero, normalFormGaugeLift_zero]
  | succ m =>
    rw [formalComposeCoeff_def, formalComposeCoeff_def, Finset.sum_range_succ',
      Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [Nat.sub_zero, Nat.zero_add,
      show ∀ a b : ℕ, a + 1 - (b + 1) = a - b from fun a b ↦ by omega]
    have htail : (∑ k ∈ Finset.range m, ((m - (k + 1)).factorial : ℂ)⁻¹ •
        iteratedDeriv (m - (k + 1)) (fun h : ℂ ↦ normalFormTransformSer F f₀ P (k + 1 + 1)
          (x, ∑ j ∈ Finset.range (m - (k + 1) + 1), h ^ j • f_tilde j x)) 0) =
        (P x)⁻¹.mulVec (∑ k ∈ Finset.range m, ((m - (k + 1)).factorial : ℂ)⁻¹ •
          iteratedDeriv (m - (k + 1)) (fun h : ℂ ↦ F (k + 1 + 1) (x, ∑ j ∈ Finset.range
            (m - (k + 1) + 1), h ^ j • normalFormGaugeLift f₀ P f_tilde j x)) 0) := by
      rw [Matrix.mulVec_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [normalFormTransformSer_add_two]
      rw [hcomp_lin (k + 2) (m - (k + 1)), Matrix.mulVec_smul]
    have h1term : ((m : ℕ).factorial : ℂ)⁻¹ • iteratedDeriv m (fun h : ℂ ↦
          normalFormTransformSer F f₀ P 1 (x, ∑ j ∈ Finset.range (m + 1), h ^ j • f_tilde j x)) 0 =
        (P x)⁻¹.mulVec (((m : ℕ).factorial : ℂ)⁻¹ • iteratedDeriv m (fun h : ℂ ↦ F 1
          (x, ∑ j ∈ Finset.range (m + 1), h ^ j • normalFormGaugeLift f₀ P f_tilde j x)) 0) -
          (if m + 1 = 1 then
            (P x)⁻¹.mulVec (deriv f₀ x) + (P x)⁻¹.mulVec ((deriv P x).mulVec (f_tilde 0 x))
          else (P x)⁻¹.mulVec ((deriv P x).mulVec (f_tilde m x))) := by
      let g₁ : ℂ → Fin N → ℂ := fun h ↦ (P x)⁻¹.mulVec (F 1 (x, f₀ x + (P x).mulVec
        (∑ j ∈ Finset.range (m + 1), h ^ j • f_tilde j x)))
      let g₂ : ℂ → Fin N → ℂ := fun _ ↦ (P x)⁻¹.mulVec (deriv f₀ x)
      let g₃ : ℂ → Fin N → ℂ := fun h ↦
        (P x)⁻¹.mulVec ((deriv P x).mulVec (∑ j ∈ Finset.range (m + 1), h ^ j • f_tilde j x))
      have hcd1 : ContDiffAt ℂ m g₁ 0 := (show g₁ = invCLM ∘ fun h : ℂ ↦ F 1 (x, ∑ j ∈
          Finset.range (m + 1), h ^ j • normalFormGaugeLift f₀ P f_tilde j x) by
            ext h i; simp [g₁, invCLM, hpoly_eq m h]) ▸ invCLM.contDiff.contDiffAt.comp 0
        (hcomp_cd 1 m)
      have hlin3 : g₃ = fun h : ℂ ↦ ∑ j ∈ Finset.range (m + 1),
          h ^ j • ((P x)⁻¹.mulVec ((deriv P x).mulVec (f_tilde j x))) := by
        ext h i; simp [g₃, Matrix.mulVec_sum, Matrix.mulVec_smul]
      have hcd3 : ContDiffAt ℂ m g₃ 0 := hlin3 ▸ (Finset.analyticAt_fun_sum _ fun j _ ↦
        (analyticAt_id.pow j).smul analyticAt_const).contDiffAt.of_le le_top
      rw [show (fun h : ℂ ↦ normalFormTransformSer F f₀ P 1 (x, ∑ j ∈ Finset.range (m + 1),
            h ^ j • f_tilde j x)) = fun h ↦ (g₁ h - g₂ h) - g₃ h by
          ext h i; simp [g₁, g₂, g₃, normalFormTransformSer_one],
        iteratedDeriv_fun_sub (hcd1.sub contDiffAt_const) hcd3, iteratedDeriv_fun_sub hcd1
          contDiffAt_const, hcomp_lin 1 m, show iteratedDeriv m g₂ 0 = if m = 0 then
            (P x)⁻¹.mulVec (deriv f₀ x) else 0 from by
          simpa [g₂] using iteratedDeriv_const (n := m) (c := (P x)⁻¹.mulVec (deriv f₀ x))
            (x := (0 : ℂ)),
        show iteratedDeriv m g₃ 0 = (m.factorial : ℂ) • ((P x)⁻¹.mulVec ((deriv P x).mulVec
            (f_tilde m x))) from hlin3 ▸ iteratedDeriv_poly_sum_zero (fun j ↦
          (P x)⁻¹.mulVec ((deriv P x).mulVec (f_tilde j x))) m, smul_sub, smul_sub,
        Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr
          (Nat.factorial_ne_zero m)), one_smul]
      cases m <;> simp [Matrix.mulVec_mulVec, sub_sub]
    simp only [normalFormTransformSer_zero]
    rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, hcomp_lin 0 (m + 1), h1term,
      htail]; cases m <;> simp [Matrix.mulVec_smul] <;> abel

private theorem differentiableOn_matrix_mulVec_prod {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℂ P] {N : ℕ} {s : Set P} {φ : P → ℂ}
    {M : ℂ → Matrix (Fin N) (Fin N) ℂ} {v : P → Fin N → ℂ} {U : Set ℂ}
    (hφ : DifferentiableOn ℂ φ s) (hmap : Set.MapsTo φ s U)
    (hM : DifferentiableOn ℂ M U) (hv : DifferentiableOn ℂ v s) :
    DifferentiableOn ℂ (fun p ↦ (M (φ p)).mulVec (v p)) s := by
  have hMent := differentiableOn_matrix_iff.mp hM
  refine differentiableOn_pi.mpr fun i ↦ ?_
  change DifferentiableOn ℂ (fun p ↦ ∑ j : Fin N, M (φ p) i j * v p j) s
  exact DifferentiableOn.fun_sum fun j _ ↦
    ((hMent i j).comp hφ hmap).mul (differentiableOn_pi.mp hv j)

private theorem differentiableOn_deriv_vec {N : ℕ} {U : Set ℂ} (hU : IsOpen U)
    {f : ℂ → Fin N → ℂ} (hf : DifferentiableOn ℂ f U) :
    DifferentiableOn ℂ (deriv f) U := fun x hx ↦
  ((hf.analyticOnNhd hU) x hx).deriv.differentiableAt.differentiableWithinAt

private theorem differentiableOn_deriv_matrix {N : ℕ} {U : Set ℂ} (hU : IsOpen U)
    {P : ℂ → Matrix (Fin N) (Fin N) ℂ} (hP : DifferentiableOn ℂ P U) :
    DifferentiableOn ℂ (deriv P) U :=
  differentiableOn_matrix_iff.mpr fun i j ↦ DifferentiableOn.congr
    (fun x hx ↦ ((differentiableOn_matrix_iff.mp hP i j).analyticOnNhd hU x
      hx).deriv.differentiableAt.differentiableWithinAt)
    fun _ hx ↦ deriv_matrix_apply (hP.differentiableAt (hU.mem_nhds hx)) i j

private theorem isFormalSolution_congr {N : ℕ} {U : Set ℂ} {Y : Set (Fin N → ℂ)}
    {F : ℕ → ℂ × (Fin N → ℂ) → (Fin N → ℂ)} {f g : ℕ → ℂ → Fin N → ℂ}
    (hfg : ∀ n, Set.EqOn (f n) (g n) U) :
    IsFormalSolution U Y F f ↔ IsFormalSolution U Y F g := by
  have fwd (a b : ℕ → ℂ → Fin N → ℂ) (hab : ∀ n, Set.EqOn (a n) (b n) U)
      (ha : IsFormalSolution U Y F a) : IsFormalSolution U Y F b := by
    rcases ha with ⟨hU, hY, ha_diff, ha0, ha_eq⟩
    refine ⟨hU, hY, fun n ↦ (ha_diff n).congr fun x hx ↦ (hab n hx).symm,
      fun x hx ↦ hab 0 hx ▸ ha0 x hx, fun x hx ↦ ?_⟩
    have hc (m : ℕ) : formalComposeCoeff F b m x = formalComposeCoeff F a m x :=
      formalComposeCoeff_congr_upto fun j _ ↦ (hab j hx).symm
    exact ⟨hc 0 ▸ (ha_eq x hx).1, fun n ↦ by
      have hev : b n =ᶠ[𝓝 x] a n :=
        Filter.eventually_of_mem (hU.mem_nhds hx) fun z hz ↦ (hab n hz).symm
      rw [hev.deriv_eq, hc (n + 1)]; exact (ha_eq x hx).2 n⟩
  exact ⟨fwd f g hfg, fwd g f fun n x hx ↦ (hfg n hx).symm⟩

/-- Formal perturbative solution correspondence under the normal-form gauge change `f = f₀ + P
f̃`: when `P` is holomorphic and invertible on `U`, `f₀ + P y ∈ Y` for
`x ∈ U, y ∈ Y_tilde`, and `f_tilde 0` maps `U` into `Y_tilde`, `f_tilde` is a formal solution
on `(U, Y_tilde)` of `normalFormTransformSer F f₀ P` iff `normalFormGaugeLift f₀ P f_tilde` is
a formal solution on `(U, Y)` of `F`. -/
theorem normalFormTransform_isFormalSolution_iff {N : ℕ} {X U : Set ℂ}
    {Y Y_tilde : Set (Fin N → ℂ)} (hX : IsOpen X) (hU : IsOpen U) (hY : IsOpen Y)
    (hYt : IsOpen Y_tilde) (hsub : U ⊆ X)
    {F : ℕ → ℂ × (Fin N → ℂ) → (Fin N → ℂ)} (hF : ∀ k, DifferentiableOn ℂ (F k) (X ×ˢ Y))
    {f₀ : ℂ → Fin N → ℂ} {P : ℂ → Matrix (Fin N) (Fin N) ℂ}
    (hf₀ : DifferentiableOn ℂ f₀ U) (hP : DifferentiableOn ℂ P U) (hP_unit : ∀ x ∈ U, IsUnit (P x))
    (hY_map : ∀ x ∈ U, ∀ y ∈ Y_tilde, f₀ x + (P x).mulVec y ∈ Y)
    {f_tilde : ℕ → ℂ → Fin N → ℂ} (hft0 : ∀ x ∈ U, f_tilde 0 x ∈ Y_tilde) :
    IsFormalSolution U Y_tilde (normalFormTransformSer F f₀ P) f_tilde ↔
      IsFormalSolution U Y F (normalFormGaugeLift f₀ P f_tilde) := by
  have hPinv := differentiableOn_matrix_inv hP hP_unit
  have mulP {v : ℂ → Fin N → ℂ} (hv : DifferentiableOn ℂ v U) :=
    differentiableOn_matrix_mulVec_prod differentiableOn_id (fun _ hx ↦ hx) hP hv
  have mulPinv {v : ℂ → Fin N → ℂ} (hv : DifferentiableOn ℂ v U) :=
    differentiableOn_matrix_mulVec_prod differentiableOn_id (fun _ hx ↦ hx) hPinv hv
  have hdiff_equiv : (∀ n, DifferentiableOn ℂ (f_tilde n) U) ↔
      (∀ n, DifferentiableOn ℂ (normalFormGaugeLift f₀ P f_tilde n) U) := by
    refine ⟨fun hft n ↦ ?_, fun hf n ↦ ?_⟩
    · cases n
      · exact hf₀.add (mulP (hft 0))
      · exact mulP (hft _)
    · cases n
      · exact (mulPinv ((hf 0).sub hf₀)).congr fun x hx ↦
          (normalFormGaugeDescend_lift (f_tilde := f_tilde) (hP_unit x hx) 0).symm
      · exact (mulPinv (hf _)).congr fun x hx ↦
          (normalFormGaugeDescend_lift (f_tilde := f_tilde) (hP_unit x hx) (_ + 1)).symm
  have hft0_Y : ∀ x ∈ U, normalFormGaugeLift f₀ P f_tilde 0 x ∈ Y := fun x hx ↦
    hY_map x hx (f_tilde 0 x) (hft0 x hx)
  have heq_at : (∀ n, DifferentiableOn ℂ (f_tilde n) U) → ∀ x ∈ U,
      (formalComposeCoeff (normalFormTransformSer F f₀ P) f_tilde 0 x = 0 ∧
        ∀ n, deriv (f_tilde n) x = formalComposeCoeff (normalFormTransformSer F f₀ P) f_tilde
          (n + 1) x) ↔
      (formalComposeCoeff F (normalFormGaugeLift f₀ P f_tilde) 0 x = 0 ∧
        ∀ n, deriv (normalFormGaugeLift f₀ P f_tilde n) x =
          formalComposeCoeff F (normalFormGaugeLift f₀ P f_tilde) (n + 1) x) := by
    intro hft_diff x hx
    have hdet := Matrix.isUnit_iff_isUnit_det (P x) |>.mp (hP_unit x hx)
    have hmulL : (P x)⁻¹ * P x = 1 := Matrix.nonsing_inv_mul (P x) hdet
    have hmulR : P x * (P x)⁻¹ = 1 := Matrix.mul_nonsing_inv (P x) hdet
    have hf₀_at := hf₀.differentiableAt (hU.mem_nhds hx)
    have hP_at := hP.differentiableAt (hU.mem_nhds hx)
    have h0_iff : formalComposeCoeff (normalFormTransformSer F f₀ P) f_tilde 0 x = 0 ↔
        formalComposeCoeff F (normalFormGaugeLift f₀ P f_tilde) 0 x = 0 := by
      rw [normalFormTransformSer_formalComposeCoeff hX hY hsub hF f_tilde 0 hx hft0_Y]
      simp only [Nat.zero_ne_add_one, ↓reduceIte]
      exact ⟨fun h ↦ by simpa [Matrix.mulVec_mulVec, hmulR] using congrArg (P x).mulVec h,
        fun h ↦ by simp [h]⟩
    have hsucc_iff (n : ℕ) : deriv (f_tilde n) x =
          formalComposeCoeff (normalFormTransformSer F f₀ P) f_tilde (n + 1) x ↔
        deriv (normalFormGaugeLift f₀ P f_tilde n) x =
          formalComposeCoeff F (normalFormGaugeLift f₀ P f_tilde) (n + 1) x := by
      have hft_at := (hft_diff n).differentiableAt (hU.mem_nhds hx)
      let c : Fin N → ℂ := if n = 0 then deriv f₀ x + (deriv P x).mulVec (f_tilde 0 x)
        else (deriv P x).mulVec (f_tilde n x)
      have hderiv : deriv (normalFormGaugeLift f₀ P f_tilde n) x =
          c + (P x).mulVec (deriv (f_tilde n) x) := by
        cases n with
        | zero =>
          change deriv (fun z ↦ f₀ z + (P z).mulVec (f_tilde 0 z)) x = _
          rw [(hf₀_at.hasDerivAt.fun_add (hasDerivAt_matrix_mulVec (hasDerivAt_matrix_deriv hP_at)
            hft_at.hasDerivAt)).deriv, ← add_assoc]
          simp only [c, ↓reduceIte]
        | succ k =>
          change deriv (fun z ↦ (P z).mulVec (f_tilde (k + 1) z)) x = _
          rw [(hasDerivAt_matrix_mulVec (hasDerivAt_matrix_deriv hP_at) hft_at.hasDerivAt).deriv]
          simp only [c, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      have hfc' : formalComposeCoeff (normalFormTransformSer F f₀ P) f_tilde (n + 1) x =
          (P x)⁻¹.mulVec (formalComposeCoeff F (normalFormGaugeLift f₀ P f_tilde) (n + 1) x) -
            (P x)⁻¹.mulVec c := by
        rw [normalFormTransformSer_formalComposeCoeff hX hY hsub hF f_tilde (n + 1) hx hft0_Y]
        cases n with
        | zero => simp [c, Matrix.mulVec_add]
        | succ k => simp [c, show 2 ≤ k + 1 + 1 by omega]
      rw [hderiv, hfc']; refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
      · have hmul := congrArg (P x).mulVec heq
        simp only [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hmulR, Matrix.one_mulVec] at hmul
        rw [hmul]; abel
      · have hmul := congrArg (P x)⁻¹.mulVec heq
        simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, hmulL, Matrix.one_mulVec] at hmul
        rw [← hmul]; abel
    exact ⟨fun ⟨h0, hs⟩ ↦ ⟨h0_iff.mp h0, fun n ↦ (hsucc_iff n).mp (hs n)⟩,
      fun ⟨h0, hs⟩ ↦ ⟨h0_iff.mpr h0, fun n ↦ (hsucc_iff n).mpr (hs n)⟩⟩
  exact ⟨fun ⟨_, _, hft_diff, _, hft_eq⟩ ↦
      ⟨hU, hY, hdiff_equiv.mp hft_diff, hft0_Y, fun x hx ↦ (heq_at hft_diff x hx).mp (hft_eq x hx)⟩,
    fun ⟨_, _, hf_diff, _, hf_eq⟩ ↦
      ⟨hU, hYt, hdiff_equiv.mpr hf_diff, hft0,
        fun x hx ↦ (heq_at (hdiff_equiv.mpr hf_diff) x hx).mpr (hf_eq x hx)⟩⟩

/-- Descend version of `normalFormTransform_isFormalSolution_iff` under
`f̃ = normalFormGaugeDescend f₀ P f`. -/
theorem normalFormTransform_isFormalSolution_descend_iff {N : ℕ} {X U : Set ℂ}
    {Y Y_tilde : Set (Fin N → ℂ)} (hX : IsOpen X) (hU : IsOpen U) (hY : IsOpen Y)
    (hYt : IsOpen Y_tilde) (hsub : U ⊆ X)
    {F : ℕ → ℂ × (Fin N → ℂ) → (Fin N → ℂ)} (hF : ∀ k, DifferentiableOn ℂ (F k) (X ×ˢ Y))
    {f₀ : ℂ → Fin N → ℂ} {P : ℂ → Matrix (Fin N) (Fin N) ℂ}
    (hf₀ : DifferentiableOn ℂ f₀ U) (hP : DifferentiableOn ℂ P U) (hP_unit : ∀ x ∈ U, IsUnit (P x))
    (hY_map : ∀ x ∈ U, ∀ y ∈ Y_tilde, f₀ x + (P x).mulVec y ∈ Y)
    {f : ℕ → ℂ → Fin N → ℂ} (hfd0 : ∀ x ∈ U, normalFormGaugeDescend f₀ P f 0 x ∈ Y_tilde) :
    IsFormalSolution U Y F f ↔ IsFormalSolution U Y_tilde (normalFormTransformSer F f₀ P)
        (normalFormGaugeDescend f₀ P f) :=
  (isFormalSolution_congr fun n x hx ↦ normalFormGaugeLift_descend (hP_unit x hx) n).symm.trans
    (normalFormTransform_isFormalSolution_iff hX hU hY hYt hsub hF hf₀ hP hP_unit hY_map
      hfd0).symm

private theorem lam_ne_zero_of_isInvertible_diag {N : ℕ} {U : Set ℂ}
    {F₀ : ℂ × (Fin N → ℂ) → (Fin N → ℂ)} {f₀ : ℂ → Fin N → ℂ}
    {P : ℂ → Matrix (Fin N) (Fin N) ℂ} {lam : Fin N → ℂ → ℂ}
    (hJ_inv : ∀ x ∈ U, (fderiv ℂ (fun y ↦ F₀ (x, y)) (f₀ x)).IsInvertible)
    (hP_unit : ∀ x ∈ U, IsUnit (P x))
    (hdiag : ∀ x ∈ U, ∀ v : Fin N → ℂ, ∀ i : Fin N,
      ((P x)⁻¹.mulVec (fderiv ℂ (fun y ↦ F₀ (x, y)) (f₀ x) ((P x).mulVec v))) i = lam i x * v i)
    {i : Fin N} {x : ℂ} (hx : x ∈ U) : lam i x ≠ 0 := by
  intro hzero; let e : Fin N → ℂ := Pi.single i (1 : ℂ)
  have hzero_vec : (P x)⁻¹.mulVec (fderiv ℂ (fun y ↦ F₀ (x, y)) (f₀ x) ((P x).mulVec e)) = 0 := by
    ext j; rw [hdiag x hx e j]
    by_cases hji : j = i
    · subst hji; simp [hzero]
    · simp [e, Pi.single_eq_of_ne hji]
  have hdet := Matrix.isUnit_iff_isUnit_det (P x) |>.mp (hP_unit x hx)
  have hPe0 : (P x).mulVec e = 0 := (hJ_inv x hx).bijective.1 <| by
    have h1 := congrArg (P x).mulVec hzero_vec
    simpa [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (P x) hdet] using h1
  have h1 := congrFun (congrArg (P x)⁻¹.mulVec hPe0) i
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul (P x) hdet, Matrix.one_mulVec] at h1
  simp [e] at h1

private theorem differentiableOn_normalFormTransformAn {N : ℕ} {X U U₀ S₀ : Set ℂ}
    {Y Y_tilde : Set (Fin N → ℂ)} (hU : IsOpen U) (hU₀_sub : U₀ ⊆ U) (hU₀_subX : U₀ ⊆ X)
    {F_an : ℂ × ℂ × (Fin N → ℂ) → (Fin N → ℂ)}
    (hFan : DifferentiableOn ℂ F_an (X ×ˢ (S₀ ×ˢ Y)))
    {f₀ : ℂ → Fin N → ℂ} (hf₀ : DifferentiableOn ℂ f₀ U)
    {P : ℂ → Matrix (Fin N) (Fin N) ℂ} (hP : DifferentiableOn ℂ P U)
    (hP_unit : ∀ x ∈ U, IsUnit (P x))
    (ha : ∀ x ∈ U₀, ∀ y ∈ Y_tilde, f₀ x + (P x).mulVec y ∈ Y) :
    DifferentiableOn ℂ (normalFormTransformAn F_an f₀ P) (U₀ ×ˢ (S₀ ×ˢ Y_tilde)) := by
  let dom := U₀ ×ˢ (S₀ ×ˢ Y_tilde)
  have hhbar : DifferentiableOn ℂ (fun p : ℂ × ℂ × (Fin N → ℂ) ↦ p.2.1) dom :=
    (differentiable_fst.comp differentiable_snd).differentiableOn
  have hy : DifferentiableOn ℂ (fun p : ℂ × ℂ × (Fin N → ℂ) ↦ p.2.2) dom :=
    (differentiable_snd.comp differentiable_snd).differentiableOn
  have hmap : Set.MapsTo (fun p : ℂ × ℂ × (Fin N → ℂ) ↦ p.1) dom U := fun _ hp ↦ hU₀_sub hp.1
  have hPinv := differentiableOn_matrix_inv hP hP_unit
  have mulPinv {v : ℂ × ℂ × (Fin N → ℂ) → Fin N → ℂ} (hv : DifferentiableOn ℂ v dom) :
      DifferentiableOn ℂ (fun p ↦ (P p.1)⁻¹.mulVec (v p)) dom :=
    differentiableOn_matrix_mulVec_prod differentiableOn_fst hmap hPinv hv
  have hΨ : DifferentiableOn ℂ
      (fun p : ℂ × ℂ × (Fin N → ℂ) ↦ (p.1, p.2.1, f₀ p.1 + (P p.1).mulVec p.2.2)) dom :=
    differentiableOn_fst.prodMk (hhbar.prodMk ((hf₀.comp differentiableOn_fst hmap).add
      (differentiableOn_matrix_mulVec_prod differentiableOn_fst hmap hP hy)))
  exact ((mulPinv (hFan.comp hΨ fun p hp ↦ ⟨hU₀_subX hp.1, hp.2.1,
      ha p.1 hp.1 p.2.2 hp.2.2⟩)).sub (hhbar.smul (mulPinv ((differentiableOn_deriv_vec hU
      hf₀).comp differentiableOn_fst hmap)))).sub (hhbar.smul (mulPinv
    (differentiableOn_matrix_mulVec_prod differentiableOn_fst hmap
      (differentiableOn_deriv_matrix hU hP) hy)))

private theorem hasLocallyUniformAsymptoticExpansion_normalFormTransform {N : ℕ}
    {X S U U₀ : Set ℂ} {Y Y_tilde : Set (Fin N → ℂ)}
    (hU : IsOpen U) (hU₀_open : IsOpen U₀) (hU₀_sub : U₀ ⊆ U) (hU₀_subX : U₀ ⊆ X)
    (hYt_open : IsOpen Y_tilde) {r_y : ℝ} (hr_y : 0 < r_y)
    (hYt_eq : Y_tilde = Metric.ball (0 : Fin N → ℂ) r_y)
    {F_an : ℂ × ℂ × (Fin N → ℂ) → (Fin N → ℂ)} {F : ℕ → ℂ × (Fin N → ℂ) → (Fin N → ℂ)}
    (hAsymp : HasLocallyUniformAsymptoticExpansion X S Y F_an F)
    {f₀ : ℂ → Fin N → ℂ} (hf₀_diff : DifferentiableOn ℂ f₀ U)
    {P : ℂ → Matrix (Fin N) (Fin N) ℂ} (hP_diff : DifferentiableOn ℂ P U)
    (hP_unit : ∀ x ∈ U, IsUnit (P x))
    (ha : ∀ x ∈ U₀, ∀ y ∈ Y_tilde, f₀ x + (P x).mulVec y ∈ Y) :
    HasLocallyUniformAsymptoticExpansion U₀ S Y_tilde
      (normalFormTransformAn F_an f₀ P) (normalFormTransformSer F f₀ P) := by
  have hPinv_diff := differentiableOn_matrix_inv hP_diff hP_unit
  have hdf₀_diff := differentiableOn_deriv_vec hU hf₀_diff
  have hdP_diff := differentiableOn_deriv_matrix hU hP_diff
  intro x₀ hx₀ y₀ hy₀
  obtain ⟨W_x, W_z, hWx_open, hWz_open, _, _, hx₀_W, hz₀_W, hbd⟩ :=
    hAsymp x₀ (hU₀_subX hx₀) (f₀ x₀ + (P x₀).mulVec y₀) (ha x₀ hx₀ y₀ hy₀)
  have hnhds : ((U₀ ∩ W_x) ×ˢ Y_tilde) ∩
      ((fun p : ℂ × (Fin N → ℂ) ↦ f₀ p.1 + (P p.1).mulVec p.2) ⁻¹' W_z) ∈ 𝓝 (x₀, y₀) := by
    have hopen := (hU₀_open.inter hWx_open).prod hYt_open
    have hmap0 : Set.MapsTo (fun p : ℂ × (Fin N → ℂ) ↦ p.1) ((U₀ ∩ W_x) ×ˢ Y_tilde) U :=
      fun _ hp ↦ hU₀_sub hp.1.1
    have hΦ : DifferentiableOn ℂ (fun p : ℂ × (Fin N → ℂ) ↦ f₀ p.1 + (P p.1).mulVec p.2)
        ((U₀ ∩ W_x) ×ˢ Y_tilde) := (hf₀_diff.comp differentiableOn_fst hmap0).add
      (differentiableOn_matrix_mulVec_prod differentiableOn_fst hmap0 hP_diff differentiableOn_snd)
    exact Filter.inter_mem (hopen.mem_nhds ⟨⟨hx₀, hx₀_W⟩, hy₀⟩)
      ((hΦ.continuousOn.continuousAt (hopen.mem_nhds ⟨⟨hx₀, hx₀_W⟩, hy₀⟩)).preimage_mem_nhds
        (hWz_open.mem_nhds hz₀_W))
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
  obtain ⟨A₁, hA₁, A₂, hA₂, hA_sub⟩ := hnhds
  obtain ⟨r_x, hr_x, hbx⟩ := Metric.mem_nhds_iff.mp hA₁
  obtain ⟨r_y', hr_y', hby⟩ := Metric.mem_nhds_iff.mp hA₂
  let V_x : Set ℂ := Metric.ball x₀ (r_x / 2); let V_y : Set (Fin N → ℂ) := Metric.ball y₀ r_y'
  have hcb_sub : Metric.closedBall x₀ (r_x / 2) ⊆ U₀ := fun x hx ↦ (hA_sub (Set.mk_mem_prod
    (hbx (Metric.closedBall_subset_ball (half_lt_self hr_x) hx))
    (hby (Metric.mem_ball_self hr_y')))).1.1.1
  have hVx_subWx : V_x ⊆ W_x := fun x hx ↦ (hA_sub (Set.mk_mem_prod
    (hbx (Metric.ball_subset_ball (half_le_self hr_x.le) hx))
    (hby (Metric.mem_ball_self hr_y')))).1.1.2
  have hVy_subYt : V_y ⊆ Y_tilde := fun y hy ↦
    (hA_sub (Set.mk_mem_prod (hbx (Metric.mem_ball_self hr_x)) (hby hy))).1.2
  have hWz_mem (x : ℂ) (hx : x ∈ V_x) (y : Fin N → ℂ) (hy : y ∈ V_y) :
      f₀ x + (P x).mulVec y ∈ W_z := (hA_sub (Set.mk_mem_prod
    (hbx (Metric.ball_subset_ball (half_le_self hr_x.le) hx)) (hby hy))).2
  obtain ⟨M₁, hM₁, hM₁_bd⟩ := exists_norm_bound_matrix_of_isCompact
    (isCompact_closedBall x₀ (r_x / 2)) (hPinv_diff.continuousOn.mono (hcb_sub.trans hU₀_sub))
  obtain ⟨M_dP, hMdP, hMdP_bd⟩ := exists_norm_bound_matrix_of_isCompact
    (isCompact_closedBall x₀ (r_x / 2)) (hdP_diff.continuousOn.mono (hcb_sub.trans hU₀_sub))
  obtain ⟨B₀', hB₀'⟩ := (isCompact_closedBall x₀ (r_x / 2)).exists_bound_of_continuousOn
    ((differentiableOn_matrix_mulVec_prod differentiableOn_id (fun _ hx ↦ hx) hPinv_diff
      hdf₀_diff).continuousOn.mono (hcb_sub.trans hU₀_sub))
  let B₀ : ℝ := max B₀' 0
  have hsub_bd (x : ℂ) (hx : x ∈ V_x) (y : Fin N → ℂ) (hy : y ∈ V_y) (h : ℂ) (v : Fin N → ℂ) :
      ‖(P x)⁻¹.mulVec v - h • ((P x)⁻¹.mulVec (deriv f₀ x)) -
          h • ((P x)⁻¹.mulVec ((deriv P x).mulVec y))‖ ≤
        M₁ * ‖v‖ + (B₀ + M₁ * (M_dP * r_y)) * ‖h‖ := by
    have hcbx := Metric.ball_subset_closedBall hx
    have hy_bd : ‖y‖ < r_y := by
      simpa [hYt_eq, Metric.mem_ball, dist_zero_right] using hVy_subYt hy
    have htri := (norm_sub_le ((P x)⁻¹.mulVec v - h • ((P x)⁻¹.mulVec (deriv f₀ x)))
      (h • ((P x)⁻¹.mulVec ((deriv P x).mulVec y)))).trans (add_le_add (norm_sub_le _ _) le_rfl)
    have h1 := mul_le_mul_of_nonneg_left ((show ‖(P x)⁻¹.mulVec (deriv f₀ x)‖ ≤ B₀' from
      hB₀' x hcbx).trans (le_max_left B₀' 0)) (norm_nonneg h)
    have h2 := mul_le_mul_of_nonneg_left ((hM₁_bd x hcbx _).trans (mul_le_mul_of_nonneg_left
      ((hMdP_bd x hcbx y).trans (mul_le_mul_of_nonneg_left hy_bd.le hMdP.le)) hM₁.le))
      (norm_nonneg h)
    rw [norm_smul, norm_smul] at htri; linarith [hM₁_bd x hcbx v]
  refine ⟨V_x, V_y, Metric.isOpen_ball, Metric.isOpen_ball,
    Metric.ball_subset_closedBall.trans hcb_sub, hVy_subYt, Metric.mem_ball_self (half_pos hr_x),
    Metric.mem_ball_self hr_y', fun n ↦ ?_⟩
  rcases n with _ | _ | m
  · obtain ⟨C₀, _, δ₀, hδ₀, hbd₀⟩ := hbd 0
    refine ⟨M₁ * C₀ + B₀ + M₁ * (M_dP * r_y), by positivity, min δ₀ 1,
      lt_min hδ₀ zero_lt_one, fun x hx y hy h hhS hh_lt ↦ ?_⟩
    have hFan_bd : ‖F_an (x, h, f₀ x + (P x).mulVec y)‖ ≤ C₀ := by
      have h0 := hbd₀ x (hVx_subWx hx) (f₀ x + (P x).mulVec y) (hWz_mem x hx y hy) h hhS
        (hh_lt.trans_le (min_le_left _ _))
      simpa using h0
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, mul_one,
      normalFormTransformAn_apply]
    exact (hsub_bd x hx y hy h _).trans ((add_le_add (mul_le_mul_of_nonneg_left hFan_bd hM₁.le)
      (mul_le_mul_of_nonneg_left (hh_lt.trans_le (min_le_right _ _)).le (by positivity))).trans_eq
      (by ring))
  · obtain ⟨C₁, _, δ₁, hδ₁, hbd₁⟩ := hbd 1
    refine ⟨M₁ * C₁ + B₀ + M₁ * (M_dP * r_y), by positivity, δ₁, hδ₁,
      fun x hx y hy h hhS hh_lt ↦ ?_⟩
    have hF_bd : ‖F_an (x, h, f₀ x + (P x).mulVec y) - F 0 (x, f₀ x + (P x).mulVec y)‖ ≤
        C₁ * ‖h‖ := by
      have h1 := hbd₁ x (hVx_subWx hx) (f₀ x + (P x).mulVec y) (hWz_mem x hx y hy) h hhS hh_lt
      simpa [Finset.sum_range_one] using h1
    rw [show normalFormTransformAn F_an f₀ P (x, h, y) -
          ∑ k ∈ Finset.range 1, h ^ k • normalFormTransformSer F f₀ P k (x, y) =
        (P x)⁻¹.mulVec (F_an (x, h, f₀ x + (P x).mulVec y) - F 0 (x, f₀ x + (P x).mulVec y)) -
          h • ((P x)⁻¹.mulVec (deriv f₀ x)) - h • ((P x)⁻¹.mulVec ((deriv P x).mulVec y)) by
      simp only [Finset.sum_range_one, pow_zero, one_smul, normalFormTransformAn_apply,
        normalFormTransformSer_zero, Matrix.mulVec_sub]; abel]
    exact (hsub_bd x hx y hy h _).trans ((add_le_add (mul_le_mul_of_nonneg_left hF_bd hM₁.le)
      le_rfl).trans_eq (by ring))
  · obtain ⟨Cn, _, δn, hδn, hbdn⟩ := hbd (m + 2)
    refine ⟨M₁ * Cn, by positivity, δn, hδn, fun x hx y hy h hhS hh_lt ↦ ?_⟩
    rw [show normalFormTransformAn F_an f₀ P (x, h, y) -
          ∑ k ∈ Finset.range (m + 2), h ^ k • normalFormTransformSer F f₀ P k (x, y) =
        (P x)⁻¹.mulVec (F_an (x, h, f₀ x + (P x).mulVec y) -
          ∑ k ∈ Finset.range (m + 2), h ^ k • F k (x, f₀ x + (P x).mulVec y)) by
      rw [normalFormTransformAn_apply, Finset.sum_range_succ', Finset.sum_range_succ',
        Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [zero_add, pow_zero, one_smul, pow_one, normalFormTransformSer_zero,
        normalFormTransformSer_one, normalFormTransformSer_add_two, Matrix.mulVec_add,
        Matrix.mulVec_sub, Matrix.mulVec_sum]
      rw [Finset.sum_congr rfl fun k _ ↦ (Matrix.mulVec_smul (P x)⁻¹ (h ^ (k + 1 + 1))
          (F (k + 1 + 1) (x, f₀ x + (P x).mulVec y))).symm,
        Matrix.mulVec_smul, smul_sub, smul_sub]; abel]
    exact (hM₁_bd x (Metric.ball_subset_closedBall hx) _).trans ((mul_le_mul_of_nonneg_left
      (hbdn x (hVx_subWx hx) (f₀ x + (P x).mulVec y) (hWz_mem x hx y hy) h hhS hh_lt)
      hM₁.le).trans_eq (by ring))

/-- **Reduction to normal form** (Lemma 1, , `project.tex:374-397`):
given a singularly perturbed system on `X × S × Y`, a holomorphic leading-order solution `f₀` on
open `U ⊆ X` with invertible partial Jacobian `J(x) = ∂_y F₀(x, f₀(x))`, and a holomorphic
diagonalization `P⁻¹ J P = diag lam` on `U`, for every relatively compact open `U₀` with
`closure U₀ ⊆ U` there exists `r_y > 0` such that on `U₀ × S × Metric.ball 0 r_y`:
1. `f₀(x) + P(x) y ∈ Y`;
2. the transformed system `(normalFormTransformAn F_an f₀ P, normalFormTransformSer F f₀ P)` is
   a singularly perturbed system in normal form with eigenvalues `lam`;
3. exact and formal solutions correspond under `f = f₀ + P f̃`. -/
theorem lemma1_normalForm_reduction {N : ℕ} {X S : Set ℂ} {Y : Set (Fin N → ℂ)}
    {F_an : ℂ × ℂ × (Fin N → ℂ) → (Fin N → ℂ)} {F : ℕ → ℂ × (Fin N → ℂ) → (Fin N → ℂ)}
    (hsys : IsSingularlyPerturbedSystem X S Y F_an F)
    {U : Set ℂ} (hU : IsOpen U) (hU_sub : U ⊆ X)
    {f₀ : ℂ → Fin N → ℂ} (hf₀_diff : DifferentiableOn ℂ f₀ U)
    (hf₀_mem : ∀ x ∈ U, f₀ x ∈ Y) (hf₀_zero : ∀ x ∈ U, F 0 (x, f₀ x) = 0)
    (hJ_inv : ∀ x ∈ U, (fderiv ℂ (fun y ↦ F 0 (x, y)) (f₀ x)).IsInvertible)
    {P : ℂ → Matrix (Fin N) (Fin N) ℂ} (hP_diff : DifferentiableOn ℂ P U)
    (hP_unit : ∀ x ∈ U, IsUnit (P x))
    {lam : Fin N → ℂ → ℂ} (hlam_diff : ∀ i, DifferentiableOn ℂ (lam i) U)
    (hdiag : ∀ x ∈ U, ∀ v : Fin N → ℂ, ∀ i : Fin N,
      ((P x)⁻¹.mulVec (fderiv ℂ (fun y ↦ F 0 (x, y)) (f₀ x) ((P x).mulVec v))) i =
        lam i x * v i)
    {U₀ : Set ℂ} (hU₀_open : IsOpen U₀) (hU₀_comp : IsCompact (closure U₀))
    (hU₀_sub : closure U₀ ⊆ U) :
    ∃ r_y > (0 : ℝ),
      let Y_tilde : Set (Fin N → ℂ) := Metric.ball (0 : Fin N → ℂ) r_y
      (∀ x ∈ U₀, ∀ y ∈ Y_tilde, f₀ x + (P x).mulVec y ∈ Y) ∧
      IsSingularlyPerturbedSystem U₀ S Y_tilde
        (normalFormTransformAn F_an f₀ P) (normalFormTransformSer F f₀ P) ∧
      IsNormalForm U₀ Y_tilde (normalFormTransformSer F f₀ P) lam ∧
      (∀ f_tilde x h, x ∈ U₀ → DifferentiableAt ℂ f_tilde x →
        (h • deriv (fun z ↦ f₀ z + (P z).mulVec (f_tilde z)) x =
            F_an (x, h, f₀ x + (P x).mulVec (f_tilde x)) ↔
          h • deriv f_tilde x = normalFormTransformAn F_an f₀ P (x, h, f_tilde x))) ∧
      (∀ f_tilde : ℕ → ℂ → Fin N → ℂ, (∀ x ∈ U₀, f_tilde 0 x ∈ Y_tilde) →
        (IsFormalSolution U₀ Y_tilde (normalFormTransformSer F f₀ P) f_tilde ↔
          IsFormalSolution U₀ Y F (normalFormGaugeLift f₀ P f_tilde))) ∧
      (∀ f : ℕ → ℂ → Fin N → ℂ, (∀ x ∈ U₀, normalFormGaugeDescend f₀ P f 0 x ∈ Y_tilde) →
        (IsFormalSolution U₀ Y F f ↔
          IsFormalSolution U₀ Y_tilde (normalFormTransformSer F f₀ P)
            (normalFormGaugeDescend f₀ P f))) := by
  obtain ⟨hX, hY, hS_open, hS_cl, hFan_diff, hF_diff, hAsymp⟩ := hsys
  have hU₀_subU : U₀ ⊆ U := subset_closure.trans hU₀_sub
  have hU₀_subX : U₀ ⊆ X := hU₀_subU.trans hU_sub
  obtain ⟨δ, hδ, hthick⟩ := exists_thickening_ball_of_compact_image hU₀_comp hY
    (hf₀_diff.continuousOn.mono hU₀_sub) fun x hx ↦ hf₀_mem x (hU₀_sub hx)
  obtain ⟨M, hM, hM_bd⟩ := exists_norm_bound_matrix_of_isCompact hU₀_comp
    (hP_diff.continuousOn.mono hU₀_sub)
  let r_y : ℝ := δ / (M + 1)
  have hr_y : 0 < r_y := by positivity
  let Y_tilde : Set (Fin N → ℂ) := Metric.ball (0 : Fin N → ℂ) r_y
  have ha : ∀ x ∈ U₀, ∀ y ∈ Y_tilde, f₀ x + (P x).mulVec y ∈ Y := fun x hx y hy ↦ by
    have hy_norm : ‖y‖ < r_y := by simpa [Y_tilde, Metric.mem_ball, dist_zero_right] using hy
    refine hthick x (subset_closure hx) ((P x).mulVec y)
      ((hM_bd x (subset_closure hx) y).trans_lt ?_)
    exact (mul_lt_mul_of_pos_left hy_norm hM).trans_le ((mul_le_mul_of_nonneg_right
      (by linarith) (by positivity)).trans_eq (mul_div_cancel₀ δ (by positivity)))
  have hPinv_diff := differentiableOn_matrix_inv hP_diff hP_unit
  have hF_tilde_diff : ∀ k, DifferentiableOn ℂ (normalFormTransformSer F f₀ P k)
      (U₀ ×ˢ Y_tilde) := fun k ↦ by
    let dom2 := U₀ ×ˢ Y_tilde
    have hmap : Set.MapsTo (fun p : ℂ × (Fin N → ℂ) ↦ p.1) dom2 U := fun _ hp ↦ hU₀_subU hp.1
    have hΦ : DifferentiableOn ℂ
        (fun p : ℂ × (Fin N → ℂ) ↦ (p.1, f₀ p.1 + (P p.1).mulVec p.2)) dom2 :=
      differentiableOn_fst.prodMk ((hf₀_diff.comp differentiableOn_fst hmap).add
        (differentiableOn_matrix_mulVec_prod differentiableOn_fst hmap
          hP_diff differentiableOn_snd))
    have mulPinv {v : ℂ × (Fin N → ℂ) → Fin N → ℂ} (hv : DifferentiableOn ℂ v dom2) :=
      differentiableOn_matrix_mulVec_prod differentiableOn_fst hmap hPinv_diff hv
    have hFk (m : ℕ) := mulPinv ((hF_diff m).comp hΦ fun p hp ↦
      ⟨hU₀_subX hp.1, ha p.1 hp.1 p.2 hp.2⟩)
    match k with
    | 0 => exact hFk 0
    | 1 =>
      exact ((hFk 1).sub (mulPinv ((differentiableOn_deriv_vec hU hf₀_diff).comp
        differentiableOn_fst hmap))).sub (mulPinv (differentiableOn_matrix_mulVec_prod
        differentiableOn_fst hmap (differentiableOn_deriv_matrix hU hP_diff) differentiableOn_snd))
    | m + 2 => exact hFk (m + 2)
  have hNF : IsNormalForm U₀ Y_tilde (normalFormTransformSer F f₀ P) lam := by
    refine ⟨by simp [Y_tilde, hr_y], fun i ↦ ⟨(hlam_diff i).mono hU₀_subU,
        fun x hx ↦ lam_ne_zero_of_isInvertible_diag hJ_inv hP_unit hdiag (hU₀_subU hx)⟩,
      fun x hx ↦ by simp [hf₀_zero x (hU₀_subU hx)], fun x hx v i ↦ ?_⟩
    have hF0_at : DifferentiableAt ℂ (fun z : Fin N → ℂ ↦ F 0 (x, z)) (f₀ x) :=
      ((hF_diff 0).comp ((differentiableOn_const x).prodMk differentiableOn_id)
        fun _ hy ↦ ⟨hU₀_subX hx, hy⟩).differentiableAt (hY.mem_nhds (hf₀_mem x (hU₀_subU hx)))
    have hfun : (fun y : Fin N → ℂ ↦ normalFormTransformSer F f₀ P 0 (x, y)) =
        ⇑(P x)⁻¹.mulVecCLM ∘ (fun z ↦ F 0 (x, z)) ∘ (fun y ↦ f₀ x + (P x).mulVec y) := by
      ext y i; simp [Matrix.mulVecCLM_apply]
    have hF0_fd : HasFDerivAt (fun z : Fin N → ℂ ↦ F 0 (x, z))
        (fderiv ℂ (fun z ↦ F 0 (x, z)) (f₀ x)) (f₀ x + (P x).mulVec 0) := by
      simpa using hF0_at.hasFDerivAt
    have hφ_fd : HasFDerivAt (fun y : Fin N → ℂ ↦ f₀ x + (P x).mulVec y) (P x).mulVecCLM 0 := by
      simpa using (hasFDerivAt_const (f₀ x) (0 : Fin N → ℂ)).add (P x).mulVecCLM.hasFDerivAt
    rw [hfun, ((P x)⁻¹.mulVecCLM.hasFDerivAt.comp 0 (hF0_fd.comp 0 hφ_fd)).fderiv]
    simpa [ContinuousLinearMap.comp_apply, Matrix.mulVecCLM_apply] using hdiag x (hU₀_subU hx) v i
  have hPu : ∀ z ∈ U₀, IsUnit (P z) := fun z hz ↦ hP_unit z (hU₀_subU hz)
  have hf₀' := hf₀_diff.mono hU₀_subU
  have hP' := hP_diff.mono hU₀_subU
  refine ⟨r_y, hr_y, ha, ⟨hU₀_open, Metric.isOpen_ball, hS_open, hS_cl,
      differentiableOn_normalFormTransformAn hU hU₀_subU hU₀_subX hFan_diff hf₀_diff hP_diff
        hP_unit ha, hF_tilde_diff, hasLocallyUniformAsymptoticExpansion_normalFormTransform hU
        hU₀_open hU₀_subU hU₀_subX Metric.isOpen_ball hr_y rfl hAsymp hf₀_diff hP_diff hP_unit
        ha⟩,
    hNF, fun f_tilde x h hx hft ↦ normalFormTransform_exact_iff hU₀_open hf₀' hP' hPu hx hft,
    fun f_tilde hft0 ↦ normalFormTransform_isFormalSolution_iff hX hU₀_open hY Metric.isOpen_ball
      hU₀_subX hF_diff hf₀' hP' hPu ha hft0,
    fun f hfd0 ↦ normalFormTransform_isFormalSolution_descend_iff hX hU₀_open hY Metric.isOpen_ball
      hU₀_subX hF_diff hf₀' hP' hPu ha hfd0⟩

private theorem taylorCoeff_eq_of_analytic_extension {N : ℕ} {X S S₀ : Set ℂ}
    {Y : Set (Fin N → ℂ)} (hX : IsOpen X) (hY : IsOpen Y)
    (hS : (0 : ℂ) ∈ closure (S \ {0})) (hS₀ : IsOpen S₀) (h0S₀ : (0 : ℂ) ∈ S₀)
    {F_an F_ext : ℂ × ℂ × (Fin N → ℂ) → (Fin N → ℂ)}
    {F : ℕ → ℂ × (Fin N → ℂ) → (Fin N → ℂ)}
    (hF_ext : DifferentiableOn ℂ F_ext (X ×ˢ (S₀ ×ˢ Y)))
    (hEq : Set.EqOn F_ext F_an (X ×ˢ ((S ∩ S₀) ×ˢ Y)))
    (hAsymp : HasLocallyUniformAsymptoticExpansion X S Y F_an F) :
    ∀ k : ℕ, ∀ x ∈ X, ∀ y ∈ Y,
      F k (x, y) = (k.factorial : ℂ)⁻¹ • iteratedDeriv k (fun h ↦ F_ext (x, h, y)) 0 := by
  intro k x hx y hy
  let φ : ℂ → Fin N → ℂ := fun h ↦ F_ext (x, h, y)
  let G : ℕ → Fin N → ℂ := fun j ↦ (j.factorial : ℂ)⁻¹ • iteratedDeriv j φ 0
  have hφ_an : AnalyticAt ℂ φ 0 :=
    (hF_ext.analyticAt_of_finiteDimensional ((hX.prod (hS₀.prod hY)).mem_nhds
      ⟨hx, h0S₀, hy⟩)).comp_of_eq (analyticAt_const.prod (analyticAt_id.prod analyticAt_const)) rfl
  obtain ⟨Wx, Wy, _, _, _, _, hxW, hyW, hbd⟩ := hAsymp x hx y hy
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    obtain ⟨C₁, _, δ₁, hδ₁, hbd₁⟩ := hbd (k + 1)
    obtain ⟨R, hR_an, hR_ev⟩ := hφ_an.exists_eventuallyEq_sum_add_pow_mul (k + 1)
    have hR_bd : ∀ᶠ h in 𝓝 (0 : ℂ), ‖R h‖ ≤ ‖R 0‖ + 1 := by
      filter_upwards [hR_an.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (R 0) zero_lt_one)]
        with h hh
      linarith [norm_sub_norm_le (R h) (R 0),
        show ‖R h - R 0‖ < 1 by simpa [Metric.mem_ball, dist_eq_norm] using hh]
    have hgood : ∀ᶠ h in 𝓝 (0 : ℂ), h ∈ S₀ ∧ ‖h‖ < δ₁ ∧ ‖R h‖ ≤ ‖R 0‖ + 1 ∧
        φ h = (∑ j ∈ Finset.range (k + 1), (h ^ j / (j.factorial : ℂ)) • iteratedDeriv j φ 0) +
          h ^ (k + 1) • R h := by
      filter_upwards [hS₀.mem_nhds h0S₀, Metric.ball_mem_nhds (0 : ℂ) hδ₁, hR_bd, hR_ev]
        with h hhS₀ hhδ₁ hhR hhφ
      exact ⟨hhS₀, by simpa [Metric.mem_ball, dist_zero_right] using hhδ₁, hhR, hhφ⟩
    refine eq_of_sub_eq_zero (norm_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
      (norm_nonneg _)))
    rw [zero_add]; let M : ℝ := max (C₁ + ‖R 0‖ + 1) 1; have hM : 0 < M := by positivity
    obtain ⟨h, ⟨hh_eps, hhS₀, hhδ₁, hhR, hhφ⟩, hhS, hh0⟩ := mem_closure_iff_nhds.mp hS _
      ((Filter.eventually_of_mem (Metric.ball_mem_nhds 0 (div_pos hε hM)) fun h hh ↦ by
        simpa [Metric.mem_ball, dist_zero_right] using hh).and hgood)
    have hphi_bd : ‖φ h - ∑ j ∈ Finset.range (k + 1), h ^ j • G j‖ ≤
        (‖R 0‖ + 1) * ‖h‖ ^ (k + 1) := by
      rw [hhφ, Finset.sum_congr rfl fun j _ ↦ show (h ^ j / (j.factorial : ℂ)) •
            iteratedDeriv j φ 0 = h ^ j • G j by simp [G, div_eq_mul_inv, mul_smul],
          add_sub_cancel_left, norm_smul, norm_pow]
      exact (mul_le_mul_of_nonneg_left hhR (pow_nonneg (norm_nonneg h) (k + 1))).trans_eq
        (mul_comm _ _)
    have hdiff_sum : (∑ j ∈ Finset.range (k + 1), h ^ j • F j (x, y)) -
        ∑ j ∈ Finset.range (k + 1), h ^ j • G j = h ^ k • (F k (x, y) - G k) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_congr rfl fun j hj ↦ by rw [ih j (Finset.mem_range.mp hj)],
        add_sub_add_left_eq_sub, smul_sub]
    have hnorm_mul : ‖h‖ ^ k * ‖F k (x, y) - G k‖ ≤ (C₁ + ‖R 0‖ + 1) * (‖h‖ ^ k * ‖h‖) := by
      rw [← pow_succ, ← norm_pow, ← norm_smul, ← hdiff_sum, show (∑ j ∈ Finset.range (k + 1),
          h ^ j • F j (x, y)) - ∑ j ∈ Finset.range (k + 1), h ^ j • G j =
        (φ h - ∑ j ∈ Finset.range (k + 1), h ^ j • G j) -
          (F_an (x, h, y) - ∑ j ∈ Finset.range (k + 1), h ^ j • F j (x, y)) by
        dsimp only [φ]; rw [hEq ⟨hx, ⟨hhS, hhS₀⟩, hy⟩]; abel]
      exact (norm_sub_le _ _).trans ((add_le_add hphi_bd
        (hbd₁ x hxW y hyW h ⟨hhS, hh0⟩ hhδ₁)).trans_eq (by ring))
    have h1 : ‖F k (x, y) - G k‖ ≤ (C₁ + ‖R 0‖ + 1) * ‖h‖ :=
      le_of_mul_le_mul_left (by linarith) (pow_pos (norm_pos_iff.mpr hh0) k)
    exact h1.trans (((mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg h)).trans
      (mul_le_mul_of_nonneg_left hh_eps.le hM.le)).trans_eq (mul_div_cancel₀ ε hM.ne'))

/-- **Preservation of holomorphic extension across `ℏ = 0`** (`project.tex:171, 403`):
if `F_ext` extends `F_an` holomorphically across `ℏ = 0` on `X ×ˢ (S₀ ×ˢ Y)` with `0 ∈ S₀`, then
on `U₀ ×ˢ (S₀ ×ˢ Y_tilde)` (with `U₀ ⊆ U ⊆ X` and `f₀ x + P(x) y ∈ Y`),
`normalFormTransformAn F_ext f₀ P` is holomorphic across `ℏ = 0`, agrees with
`normalFormTransformAn F_an f₀ P` on `U₀ ×ˢ ((S ∩ S₀) ×ˢ Y_tilde)`, and has Taylor series
coefficients at `ℏ = 0` equal to `normalFormTransformSer F f₀ P`. -/
theorem normalFormTransformAn_holomorphic_across_zero {N : ℕ} {X S S₀ : Set ℂ}
    {Y Y_tilde : Set (Fin N → ℂ)} {F_an F_ext : ℂ × ℂ × (Fin N → ℂ) → (Fin N → ℂ)}
    {F : ℕ → ℂ × (Fin N → ℂ) → (Fin N → ℂ)} (hsys : IsSingularlyPerturbedSystem X S Y F_an F)
    (hS₀ : IsOpen S₀) (h0S₀ : (0 : ℂ) ∈ S₀)
    (hF_ext : DifferentiableOn ℂ F_ext (X ×ˢ (S₀ ×ˢ Y)))
    (hEq : Set.EqOn F_ext F_an (X ×ˢ ((S ∩ S₀) ×ˢ Y)))
    {U U₀ : Set ℂ} (hU : IsOpen U) (hU_sub : U ⊆ X) (hU₀_sub : U₀ ⊆ U)
    {f₀ : ℂ → Fin N → ℂ} (hf₀_diff : DifferentiableOn ℂ f₀ U)
    {P : ℂ → Matrix (Fin N) (Fin N) ℂ} (hP_diff : DifferentiableOn ℂ P U)
    (hP_unit : ∀ x ∈ U, IsUnit (P x))
    (ha : ∀ x ∈ U₀, ∀ y ∈ Y_tilde, f₀ x + (P x).mulVec y ∈ Y) :
    DifferentiableOn ℂ (normalFormTransformAn F_ext f₀ P) (U₀ ×ˢ (S₀ ×ˢ Y_tilde)) ∧
      Set.EqOn (normalFormTransformAn F_ext f₀ P) (normalFormTransformAn F_an f₀ P)
        (U₀ ×ˢ ((S ∩ S₀) ×ˢ Y_tilde)) ∧
      ∀ k : ℕ, ∀ x ∈ U₀, ∀ y ∈ Y_tilde, normalFormTransformSer F f₀ P k (x, y) =
        (k.factorial : ℂ)⁻¹ •
          iteratedDeriv k (fun h ↦ normalFormTransformAn F_ext f₀ P (x, h, y)) 0 := by
  obtain ⟨hX, hY, _, hS_cl, _, _, hAsymp⟩ := hsys
  have hU₀_subX : U₀ ⊆ X := hU₀_sub.trans hU_sub
  refine ⟨differentiableOn_normalFormTransformAn hU hU₀_sub hU₀_subX hF_ext hf₀_diff hP_diff
      hP_unit ha, fun p hp ↦ by
      simp only [normalFormTransformAn_apply]
      rw [hEq (show (p.1, p.2.1, f₀ p.1 + (P p.1).mulVec p.2.2) ∈ X ×ˢ ((S ∩ S₀) ×ˢ Y) from
        ⟨hU₀_subX hp.1, hp.2.1, ha p.1 hp.1 p.2.2 hp.2.2⟩)],
    fun k x hx y hy ↦ ?_⟩
  have hF_taylor := taylorCoeff_eq_of_analytic_extension hX hY hS_cl hS₀ h0S₀ hF_ext hEq hAsymp
  have hcd_ext : ContDiffAt ℂ k (fun h ↦ F_ext (x, h, f₀ x + (P x).mulVec y)) 0 :=
    ((hF_ext.analyticAt_of_finiteDimensional ((hX.prod (hS₀.prod hY)).mem_nhds
      ⟨hU₀_subX hx, h0S₀, ha x hx y hy⟩)).comp_of_eq
      (analyticAt_const.prod (analyticAt_id.prod analyticAt_const)) rfl).contDiffAt.of_le le_top
  let invCLM := (P x)⁻¹.mulVecCLM
  let g₁ : ℂ → Fin N → ℂ := fun h ↦ (P x)⁻¹.mulVec (F_ext (x, h, f₀ x + (P x).mulVec y))
  have hlin_id : g₁ = invCLM ∘ fun h : ℂ ↦ F_ext (x, h, f₀ x + (P x).mulVec y) := by
    ext h i; simp [g₁, invCLM]
  have hcd1 : ContDiffAt ℂ k g₁ 0 := hlin_id ▸ invCLM.contDiff.contDiffAt.comp 0 hcd_ext
  have hcd_smul (v : Fin N → ℂ) : ContDiffAt ℂ k (fun h : ℂ ↦ h • v) 0 :=
    (analyticAt_id.smul analyticAt_const).contDiffAt.of_le le_top
  have hderiv_smul (v : Fin N → ℂ) :
      iteratedDeriv k (fun h : ℂ ↦ h • v) 0 = if k = 1 then v else 0 := by
    rw [show (fun h : ℂ ↦ h • v) = fun h : ℂ ↦ id h • v from rfl, iteratedDeriv_smul_const
      (analyticAt_id.contDiffAt.of_le le_top), iteratedDeriv_id]; split_ifs with h0 h1 <;> simp_all
  rw [show (fun h ↦ normalFormTransformAn F_ext f₀ P (x, h, y)) = fun h ↦ (g₁ h -
        h • ((P x)⁻¹.mulVec (deriv f₀ x))) - h • ((P x)⁻¹.mulVec ((deriv P x).mulVec y)) by
        ext h i; simp [g₁],
    iteratedDeriv_fun_sub (hcd1.sub (hcd_smul _)) (hcd_smul _), iteratedDeriv_fun_sub hcd1
      (hcd_smul _), show iteratedDeriv k g₁ 0 = (P x)⁻¹.mulVec (iteratedDeriv k (fun h ↦
        F_ext (x, h, f₀ x + (P x).mulVec y)) 0) from by
      rw [hlin_id, clm_iteratedDeriv_comp invCLM hcd_ext, Matrix.mulVecCLM_apply],
    hderiv_smul, hderiv_smul, smul_sub, smul_sub, ← Matrix.mulVec_smul, ← hF_taylor k x
      (hU₀_subX hx) (f₀ x + (P x).mulVec y) (ha x hx y hy)]
  rcases k with _ | _ | _ <;> simp

end Lemma1Reduction

section LocalDiagonalization

/-- **Local holomorphic matrix diagonalization** (`project.tex:398`): if `J : ℂ → M_N(ℂ)` is
holomorphic on an open set `U` around `x₀` and `J(x₀)` has `N` distinct eigenvalues `μ` with
nonzero eigenvectors `v₀`, then on an open ball `Metric.ball x₀ r ⊆ U` there exist holomorphic
eigenvalues `lam` (`lam i x₀ = μ i`) and a holomorphic invertible matrix `P` such that
`P(x)⁻¹ J(x) P(x) = diag (lam 0 x, ..., lam (N-1) x)`. -/
theorem exists_local_holomorphic_matrix_diagonalization {N : ℕ} {U : Set ℂ} (hU : IsOpen U)
    {J : ℂ → Matrix (Fin N) (Fin N) ℂ} (hJ : DifferentiableOn ℂ J U)
    {x₀ : ℂ} (hx₀ : x₀ ∈ U) {μ : Fin N → ℂ} (hμ_inj : Pairwise (fun i j ↦ μ i ≠ μ j))
    {v₀ : Fin N → Fin N → ℂ} (hv₀_ne : ∀ i, v₀ i ≠ 0)
    (hv₀_eig : ∀ i, (J x₀).mulVec (v₀ i) = μ i • v₀ i) :
    ∃ (r : ℝ) (P : ℂ → Matrix (Fin N) (Fin N) ℂ) (lam : Fin N → ℂ → ℂ),
      0 < r ∧ Metric.ball x₀ r ⊆ U ∧
      DifferentiableOn ℂ P (Metric.ball x₀ r) ∧ (∀ x ∈ Metric.ball x₀ r, IsUnit (P x)) ∧
      (∀ i, DifferentiableOn ℂ (lam i) (Metric.ball x₀ r)) ∧ (∀ i, lam i x₀ = μ i) ∧
      (∀ x ∈ Metric.ball x₀ r, (P x)⁻¹ * J x * P x = Matrix.diagonal (fun i ↦ lam i x)) ∧
      (∀ x ∈ Metric.ball x₀ r, ∀ v : Fin N → ℂ, ∀ i : Fin N,
        ((P x)⁻¹.mulVec ((J x).mulVec ((P x).mulVec v))) i = lam i x * v i) := by
  have hμ_fn : Function.Injective μ := fun i j hij ↦ by_contra fun hne ↦ hμ_inj hne hij
  have hroot : ∀ i : Fin N, (J x₀).charpoly.IsRoot (μ i) := fun i ↦ by
    rw [Polynomial.IsRoot.def, Matrix.eval_charpoly]
    obtain ⟨a, ha⟩ := Function.ne_iff.mp (hv₀_ne i)
    refine Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors (v := v₀ i) (by
      ext r; have hmul := congrFun (hv₀_eig i) r
      simp [Matrix.sub_mulVec, Matrix.scalar_apply, hmul]) (mem_nonZeroDivisors_of_ne_zero ha)
  have hcp_sep : (J x₀).charpoly.Separable :=
    ((Sym.toMonic_ofFn_eq_of_forall_isRoot (Matrix.charpoly_monic (J x₀))
      ((Matrix.charpoly_natDegree_eq_dim (J x₀)).trans (Fintype.card_fin N)) hμ_fn hroot).symm.trans
        (Sym.toMonic_ofFn μ)) ▸ Polynomial.separable_prod_X_sub_C_iff.mpr hμ_fn
  have hderiv_det (i : Fin N) : HasDerivAt (fun t : ℂ ↦ (Matrix.scalar (Fin N) t - J x₀).det)
      ((Matrix.scalar (Fin N) (μ i) - J x₀).adjugate.trace) (μ i) := by
    have hA := Matrix.hasDerivAt_det_of_entries_adjugate (A' := (1 : Matrix (Fin N) (Fin N) ℂ))
      (A := fun t ↦ Matrix.scalar (Fin N) t - J x₀) (t := μ i) fun a b ↦ by
      by_cases hab : a = b
      · subst hab; simpa [Matrix.scalar_apply] using (hasDerivAt_id (μ i)).sub_const (J x₀ a a)
      · simpa [Matrix.scalar_apply, hab] using hasDerivAt_const (μ i) (-J x₀ a b)
    simpa only [Matrix.mul_one] using hA
  have hderiv_ne (i : Fin N) :
      deriv (fun t : ℂ ↦ (Matrix.scalar (Fin N) t - J x₀).det) (μ i) ≠ 0 := by
    rw [show (fun t : ℂ ↦ (Matrix.scalar (Fin N) t - J x₀).det) = (J x₀).charpoly.eval from
      funext fun t ↦ (Matrix.eval_charpoly (J x₀) t).symm, Polynomial.deriv]
    simpa using hcp_sep.eval₂_derivative_ne_zero (RingHom.id ℂ) (by simpa using (hroot i).eq_zero)
  have hdiag_ne (i : Fin N) :
      ∃ k : Fin N, (Matrix.scalar (Fin N) (μ i) - J x₀).adjugate k k ≠ 0 := by
    have htr : (Matrix.scalar (Fin N) (μ i) - J x₀).adjugate.trace ≠ 0 :=
      (hderiv_det i).deriv ▸ hderiv_ne i
    by_contra h; push Not at h
    exact htr (by rw [Matrix.trace]; exact Finset.sum_eq_zero fun k _ ↦ h k)
  choose idx hidx using hdiag_ne
  let G_det : ℂ × ℂ → ℂ := fun p ↦ (Matrix.scalar (Fin N) p.2 - J p.1).det
  have hG_diff : DifferentiableOn ℂ G_det (U ×ˢ Set.univ) := by
    have hJent := differentiableOn_matrix_iff.mp hJ
    have hfst : DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ p.1) (U ×ˢ Set.univ) := differentiableOn_fst
    have hsnd : DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ p.2) (U ×ˢ Set.univ) := differentiableOn_snd
    have hmap : Set.MapsTo (fun p : ℂ × ℂ ↦ p.1) (U ×ˢ Set.univ) U := fun _ hp ↦ hp.1
    simp_rw [G_det, Matrix.det_apply']
    refine DifferentiableOn.fun_sum fun σ _ ↦ ?_
    let g : Fin N → ℂ × ℂ → ℂ := fun a p ↦ (Matrix.scalar (Fin N) p.2 - J p.1) (σ a) a
    have hterm (a : Fin N) : DifferentiableOn ℂ (g a) (U ×ˢ Set.univ) := by
      by_cases hσ : σ a = a
      · exact (hsnd.sub ((hJent a a).comp hfst hmap)).congr fun _ _ ↦ by simp [g, hσ]
      · exact ((hJent (σ a) a).comp hfst hmap).neg.congr fun _ _ ↦ by simp [g, hσ]
    have hprod_aux (s : Finset (Fin N)) :
        DifferentiableOn ℂ (fun p ↦ ∏ a ∈ s, g a p) (U ×ˢ Set.univ) := by
      induction s using Finset.induction with
      | empty => simp [differentiableOn_const]
      | insert a s has ih =>
        exact ((hterm a).mul ih).congr fun p _ ↦ by rw [Finset.prod_insert has]; rfl
    simpa [g, Units.smul_def, zsmul_eq_mul] using
      (hprod_aux Finset.univ).const_mul ((Equiv.Perm.sign σ : ℤ) : ℂ)
  have hbranch (i : Fin N) : ∃ g : ℂ → ℂ, AnalyticAt ℂ g x₀ ∧ g x₀ = μ i ∧
      ∀ᶠ x in 𝓝 x₀, G_det (x, g x) = 0 := by
    obtain ⟨g, hg_an, hg0, hgev, _⟩ := ((hG_diff.analyticAt_of_finiteDimensional
      ((hU.prod isOpen_univ).mem_nhds ⟨hx₀, trivial⟩) : AnalyticAt ℂ G_det (x₀,
        μ i))).exists_analyticAt_eventually_eq_zero_iff
      (by dsimp only [G_det]; rw [← Matrix.eval_charpoly]; exact (hroot i).eq_zero) (hderiv_ne i)
    exact ⟨g, hg_an, hg0, hgev⟩
  choose lam hlam_an hlam_at hlam_det using hbranch
  let P : ℂ → Matrix (Fin N) (Fin N) ℂ := fun x ↦
    Matrix.of fun a j ↦ (Matrix.scalar (Fin N) (lam j x) - J x).adjugate a (idx j)
  have hP_eig (x : ℂ) (j : Fin N) (hdet : (Matrix.scalar (Fin N) (lam j x) - J x).det = 0) :
      (J x).mulVec ((P x).col j) = lam j x • (P x).col j := by
    let B : Matrix (Fin N) (Fin N) ℂ := Matrix.scalar (Fin N) (lam j x) - J x
    have hB0 : B.mulVec ((P x).col j) = 0 := by
      rw [show (P x).col j = B.adjugate.mulVec (Pi.single (idx j) 1) from by
        ext a; rw [Matrix.mulVec_single_one]; rfl, Matrix.mulVec_mulVec, Matrix.mul_adjugate,
        hdet, zero_smul, Matrix.zero_mulVec]
    ext a; have h0 := congrFun hB0 a
    simp only [B, Matrix.sub_mulVec, Matrix.scalar_apply, Pi.sub_apply, Matrix.mulVec_diagonal,
      Pi.zero_apply] at h0
    simpa [Pi.smul_apply, smul_eq_mul] using (sub_eq_zero.mp h0).symm
  have hP_x₀_unit : IsUnit (P x₀) := by
    rw [← Matrix.linearIndependent_col_iff_isUnit]
    refine Module.End.eigenvectors_linearIndependent' (J x₀).toLin' μ hμ_fn (P x₀).col fun j ↦ ?_
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
    have hdet0 : (Matrix.scalar (Fin N) (lam j x₀) - J x₀).det = 0 := by
      rw [hlam_at j, ← Matrix.eval_charpoly]; exact (hroot j).eq_zero
    exact ⟨by simpa [hlam_at j] using hP_eig x₀ j hdet0,
      fun h0 ↦ hidx j (by simpa [P, hlam_at j] using congrFun h0 (idx j))⟩
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.mp (show {x : ℂ | x ∈ U ∧ ∀ i : Fin N,
      DifferentiableAt ℂ (lam i) x ∧ (Matrix.scalar (Fin N) (lam i x) - J x).det = 0} ∈ 𝓝 x₀ by
    filter_upwards [hU.mem_nhds hx₀, Filter.eventually_all.mpr fun i ↦
      ((hlam_an i).eventually_analyticAt.mono fun _ h ↦ h.differentiableAt).and (hlam_det i)]
      with x hx hi; exact ⟨hx, hi⟩)
  have hlam_diff₁ : ∀ i, DifferentiableOn ℂ (lam i) (Metric.ball x₀ r₁) := fun i x hx ↦
    ((hball₁ hx).2 i).1.differentiableWithinAt
  have hP_diff₁ : DifferentiableOn ℂ P (Metric.ball x₀ r₁) := differentiableOn_matrix_iff.mpr
    fun _ j ↦ by
      have hJ_ball (r s : Fin N) := (differentiableOn_matrix_iff.mp hJ r s).mono
        fun x hx ↦ (hball₁ hx).1
      have hBj : DifferentiableOn ℂ (fun x ↦ Matrix.scalar (Fin N) (lam j x) - J x)
          (Metric.ball x₀ r₁) := differentiableOn_matrix_iff.mpr fun r s ↦ by
        by_cases hrs : r = s
        · subst hrs; exact ((hlam_diff₁ j).fun_sub (hJ_ball r r)).congr fun _ _ ↦ by
            simp [Matrix.scalar_apply]
        · exact (hJ_ball r s).neg.congr fun _ _ ↦ by simp [Matrix.scalar_apply, hrs]
      simp_rw [P, Matrix.of_apply, Matrix.adjugate_apply]
      refine differentiableOn_matrix_det (differentiableOn_matrix_iff.mpr fun r s ↦ ?_)
      by_cases hr : r = idx j
      · subst hr; simp [Matrix.updateRow_self, differentiableOn_const]
      · simpa [Matrix.updateRow_ne hr] using differentiableOn_matrix_iff.mp hBj r s
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.mem_nhds_iff.mp
    (((differentiableOn_matrix_det hP_diff₁).continuousOn.continuousAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₁))).preimage_mem_nhds
      (isOpen_ne.mem_nhds (Matrix.isUnit_iff_isUnit_det _ |>.mp hP_x₀_unit).ne_zero))
  let r : ℝ := min r₁ r₂
  have hsub₁ : Metric.ball x₀ r ⊆ Metric.ball x₀ r₁ := Metric.ball_subset_ball (min_le_left _ _)
  have hunit : ∀ x ∈ Metric.ball x₀ r, IsUnit (P x) := fun x hx ↦ (Matrix.isUnit_iff_isUnit_det
    (P x)).mpr (Ne.isUnit (hball₂ (Metric.ball_subset_ball (min_le_right r₁ r₂) hx)))
  have hdiag_mat : ∀ x ∈ Metric.ball x₀ r,
      (P x)⁻¹ * J x * P x = Matrix.diagonal (fun i ↦ lam i x) := fun x hx ↦ by
    have hJP : J x * P x = P x * Matrix.diagonal (fun i ↦ lam i x) := Matrix.ext_of_mulVec_single
      fun j ↦ by rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_single_one,
        Matrix.diagonal_mulVec_single, mul_one, Matrix.mulVec_single, op_smul_eq_smul,
        hP_eig x j ((hball₁ (hsub₁ hx)).2 j).2]
    rw [Matrix.mul_assoc, hJP, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul (P x)
      (Matrix.isUnit_iff_isUnit_det (P x) |>.mp (hunit x hx)), Matrix.one_mul]
  refine ⟨r, P, lam, lt_min hr₁ hr₂, fun x hx ↦ (hball₁ (hsub₁ hx)).1, hP_diff₁.mono hsub₁,
    hunit, fun i ↦ (hlam_diff₁ i).mono hsub₁, hlam_at, hdiag_mat, fun x hx v i ↦ ?_⟩
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hdiag_mat x hx, Matrix.mulVec_diagonal]

/-- **Local holomorphic diagonalization of a regular system** (`project.tex:398, 405`): near any
regular point `(x₀, y₀)` where `J(x₀) = ∂_y F₀(x₀, y₀)` has `N` distinct eigenvalues `μ`,
there exist `r > 0`, a holomorphic leading-order solution `f₀` on `Metric.ball x₀ r` with
`f₀ x₀ = y₀`, holomorphic invertible `P`, and nonvanishing holomorphic `lam` (`lam i x₀ = μ i`)
diagonalizing `∂_y F₀(x, f₀(x))`. -/
theorem exists_local_holomorphic_diagonalization {N : ℕ} {X : Set ℂ} {Y : Set (Fin N → ℂ)}
    (hX : IsOpen X) (hY : IsOpen Y)
    {F : ℕ → ℂ × (Fin N → ℂ) → (Fin N → ℂ)}
    (hF₀ : DifferentiableOn ℂ (F 0) (X ×ˢ Y))
    {x₀ : ℂ} {y₀ : Fin N → ℂ} (hreg : IsRegularPoint X Y F x₀ y₀)
    {μ : Fin N → ℂ} (hμ_inj : Pairwise (fun i j ↦ μ i ≠ μ j))
    {v₀ : Fin N → Fin N → ℂ} (hv₀_ne : ∀ i, v₀ i ≠ 0)
    (hv₀_eig : ∀ i, fderiv ℂ (fun y ↦ F 0 (x₀, y)) y₀ (v₀ i) = μ i • v₀ i) :
    ∃ (r : ℝ) (f₀ : ℂ → Fin N → ℂ) (P : ℂ → Matrix (Fin N) (Fin N) ℂ) (lam : Fin N → ℂ → ℂ),
      0 < r ∧ Metric.ball x₀ r ⊆ X ∧
      DifferentiableOn ℂ f₀ (Metric.ball x₀ r) ∧ f₀ x₀ = y₀ ∧
      (∀ x ∈ Metric.ball x₀ r, f₀ x ∈ Y) ∧ (∀ x ∈ Metric.ball x₀ r, F 0 (x, f₀ x) = 0) ∧
      (∀ x ∈ Metric.ball x₀ r, (fderiv ℂ (fun y ↦ F 0 (x, y)) (f₀ x)).IsInvertible) ∧
      DifferentiableOn ℂ P (Metric.ball x₀ r) ∧ (∀ x ∈ Metric.ball x₀ r, IsUnit (P x)) ∧
      (∀ i, DifferentiableOn ℂ (lam i) (Metric.ball x₀ r)) ∧ (∀ i, lam i x₀ = μ i) ∧
      (∀ i, ∀ x ∈ Metric.ball x₀ r, lam i x ≠ 0) ∧
      (∀ x ∈ Metric.ball x₀ r, ∀ v : Fin N → ℂ, ∀ i : Fin N,
        ((P x)⁻¹.mulVec (fderiv ℂ (fun y ↦ F 0 (x, y)) (f₀ x) ((P x).mulVec v))) i =
          lam i x * v i) := by
  obtain ⟨hx₀, hy₀, hF₀0, hJ₀_inv⟩ := hreg
  have hG_diff : ∀ᶠ p in 𝓝 (x₀, y₀), DifferentiableAt ℂ (F 0) p := Filter.eventually_of_mem
    ((hX.prod hY).mem_nhds ⟨hx₀, hy₀⟩) fun p hp ↦ hF₀.differentiableAt ((hX.prod hY).mem_nhds hp)
  have hpartial : fderiv ℂ (F 0) (x₀, y₀) ∘L ContinuousLinearMap.inr ℂ ℂ (Fin N → ℂ) =
      fderiv ℂ (fun y ↦ F 0 (x₀, y)) y₀ := ((hF₀.differentiableAt ((hX.prod hY).mem_nhds
    ⟨hx₀, hy₀⟩)).hasFDerivAt.comp y₀ (hasFDerivAt_prodMk_right x₀ y₀)).fderiv.symm
  obtain ⟨ψ, hψ_an, hψ₀, hψ_eq, _⟩ :=
    TauCeti.exists_jointImplicitFunction_of_eventually_differentiableAt hG_diff (hpartial ▸ hJ₀_inv)
  rw [hF₀0] at hψ_an hψ₀ hψ_eq
  let f₀ : ℂ → Fin N → ℂ := fun x ↦ ψ (x, 0)
  have hmap0 : ContinuousAt (fun x : ℂ ↦ (x, (0 : Fin N → ℂ))) x₀ :=
    continuousAt_id.prodMk continuousAt_const
  have hψ_an0 : ∀ᶠ x in 𝓝 x₀, AnalyticAt ℂ ψ (x, 0) := hmap0.tendsto.eventually hψ_an
  have hev₁ : {x : ℂ | x ∈ X ∧ DifferentiableAt ℂ f₀ x ∧ f₀ x ∈ Y ∧ F 0 (x, f₀ x) = 0} ∈ 𝓝 x₀ := by
    have hf₀_mem_ev : ∀ᶠ x in 𝓝 x₀, f₀ x ∈ Y := ((hψ_an0.self_of_nhds.comp_of_eq
      (analyticAt_id.prod analyticAt_const) rfl).continuousAt).preimage_mem_nhds
      (hY.mem_nhds (by simpa [f₀] using hψ₀.symm ▸ hy₀))
    filter_upwards [hX.mem_nhds hx₀, hψ_an0.mono fun x hx ↦ (hx.comp_of_eq
      (analyticAt_id.prod analyticAt_const) rfl).differentiableAt, hf₀_mem_ev,
      hmap0.tendsto.eventually hψ_eq] with x hx hd hm hz; exact ⟨hx, hd, hm, hz⟩
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.mp hev₁
  have hf₀_diff₁ : DifferentiableOn ℂ f₀ (Metric.ball x₀ r₁) := fun x hx ↦
    (hball₁ hx).2.1.differentiableWithinAt
  have hJ_map (x : ℂ) (v : Fin N → ℂ) :
      (Matrix.of fun i j ↦ fderiv ℂ (fun y ↦ F 0 (x, y)) (f₀ x) (Pi.single j 1) i).mulVec v =
        fderiv ℂ (fun y ↦ F 0 (x, y)) (f₀ x) v := by
    have hv : v = ∑ j : Fin N, v j • Pi.single j (1 : ℂ) := by ext a; simp [Pi.single_apply]
    conv_rhs => rw [hv, map_sum]
    ext a; simp [Matrix.mulVec, dotProduct, map_smul, mul_comm]
  let J : ℂ → Matrix (Fin N) (Fin N) ℂ := fun x ↦
    Matrix.of fun i j ↦ fderiv ℂ (fun y ↦ F 0 (x, y)) (f₀ x) (Pi.single j 1) i
  have hJ_diff : DifferentiableOn ℂ J (Metric.ball x₀ r₁) := differentiableOn_matrix_iff.mpr
    fun i j ↦ (differentiableOn_pi.mp ((differentiableOn_partialJacobian hX Metric.isOpen_ball hY
      (fun x hx ↦ (hball₁ hx).1) hF₀ hf₀_diff₁ (fun x hx ↦ (hball₁ hx).2.2.1)).clm_apply
      (differentiableOn_const (Pi.single j 1)))) i
  obtain ⟨r₂, P, lam, hr₂, hsub₂, hP_diff, hP_unit, hlam_diff, hlam_at, _, hdiag⟩ :=
    exists_local_holomorphic_matrix_diagonalization Metric.isOpen_ball hJ_diff
      (Metric.mem_ball_self hr₁) hμ_inj hv₀_ne fun i ↦ by
        rw [hJ_map x₀, show f₀ x₀ = y₀ from hψ₀]; exact hv₀_eig i
  have hμ_ne : ∀ i : Fin N, μ i ≠ 0 := fun i h0 ↦ hv₀_ne i <|
    hJ₀_inv.bijective.1 (by simpa [h0] using hv₀_eig i)
  obtain ⟨r₃, hr₃, hball₃⟩ := Metric.mem_nhds_iff.mp (show {x : ℂ | ∀ i : Fin N, lam i x ≠ 0} ∈
      𝓝 x₀ from Filter.eventually_all.mpr fun i ↦ ((hlam_diff i).continuousOn.continuousAt
      (Metric.ball_mem_nhds x₀ hr₂)).preimage_mem_nhds
      (isOpen_ne.mem_nhds (by simpa [hlam_at i] using hμ_ne i)))
  let r : ℝ := min r₂ r₃
  have hr₂_sub : Metric.ball x₀ r ⊆ Metric.ball x₀ r₂ := Metric.ball_subset_ball (min_le_left _ _)
  have hr₁_sub : Metric.ball x₀ r ⊆ Metric.ball x₀ r₁ := hr₂_sub.trans hsub₂
  have hlam_ne (i : Fin N) (x : ℂ) (hx : x ∈ Metric.ball x₀ r) : lam i x ≠ 0 :=
    hball₃ (Metric.ball_subset_ball (min_le_right r₂ r₃) hx) i
  have hdiag' (x : ℂ) (hx : x ∈ Metric.ball x₀ r) (v : Fin N → ℂ) (i : Fin N) :
      ((P x)⁻¹.mulVec (fderiv ℂ (fun y ↦ F 0 (x, y)) (f₀ x) ((P x).mulVec v))) i =
        lam i x * v i := by rw [← hJ_map x]; exact hdiag x (hr₂_sub hx) v i
  have hJ_inv (x : ℂ) (hx : x ∈ Metric.ball x₀ r) :
      (fderiv ℂ (fun y ↦ F 0 (x, y)) (f₀ x)).IsInvertible := by
    let L := fderiv ℂ (fun y ↦ F 0 (x, y)) (f₀ x)
    have hmulR := Matrix.mul_nonsing_inv (P x) (Matrix.isUnit_iff_isUnit_det _ |>.mp
      (hP_unit x (hr₂_sub hx)))
    have hPinv (v : Fin N → ℂ) : (P x).mulVec ((P x)⁻¹.mulVec v) = v := by
      simp [Matrix.mulVec_mulVec, hmulR]
    have hcont : Continuous (fun v : Fin N → ℂ ↦
        (P x).mulVecCLM (fun i ↦ (lam i x)⁻¹ * (P x)⁻¹.mulVecCLM v i)) :=
      (P x).mulVecCLM.continuous.comp (continuous_pi fun i ↦
        continuous_const.mul ((continuous_apply i).comp (P x)⁻¹.mulVecCLM.continuous))
    refine ⟨{ toFun := L,
              invFun := fun v ↦ (P x).mulVec (fun i ↦ (lam i x)⁻¹ * ((P x)⁻¹.mulVec v i)),
              left_inv := fun v ↦ by
                have hL_eq : (P x)⁻¹.mulVec (L v) = fun i ↦ lam i x * ((P x)⁻¹.mulVec v i) := by
                  ext i; conv_lhs => rw [← hPinv v]; exact hdiag' x hx ((P x)⁻¹.mulVec v) i
                simp [hL_eq, hlam_ne _ x hx, hPinv],
              right_inv := fun v ↦ by
                have hL_eq : (P x)⁻¹.mulVec (L ((P x).mulVec
                    (fun i ↦ (lam i x)⁻¹ * ((P x)⁻¹.mulVec v i)))) = (P x)⁻¹.mulVec v := by
                  ext i; rw [hdiag' x hx _ i, mul_inv_cancel_left₀ (hlam_ne i x hx)]
                simpa [hPinv] using congrArg (P x).mulVec hL_eq,
              map_add' := map_add L, map_smul' := map_smul L, continuous_toFun := L.continuous,
              continuous_invFun := by simpa only [Matrix.mulVecCLM_apply] using hcont },
      by ext v; rfl⟩
  exact ⟨r, f₀, P, lam, lt_min hr₂ hr₃, hr₁_sub.trans fun x hx ↦ (hball₁ hx).1, hf₀_diff₁.mono
    hr₁_sub, hψ₀, fun x hx ↦ (hball₁ (hr₁_sub hx)).2.2.1, fun x hx ↦ (hball₁ (hr₁_sub hx)).2.2.2,
    hJ_inv, hP_diff.mono hr₂_sub, fun x hx ↦ hP_unit x (hr₂_sub hx),
    fun i ↦ (hlam_diff i).mono hr₂_sub, hlam_at, hlam_ne, hdiag'⟩

end LocalDiagonalization

section NonVacuityWitness

/-- Concrete `N = 2` non-vacuity witness with proper open target domain
`Y = {y : Fin 2 → ℂ | y 0 ≠ 0} ≠ Set.univ`: for
`F_an (x, h, y) = ![(y 0)⁻¹ - (1 + x) + y 1 + h, 2 * y 1 + x * (y 0 - 1) + h]` around
`(x₀, y₀) = (0, ![1, 0])`, the system is regular with distinct Jacobian eigenvalues `μ = ![-1, 2]`,
admits a local holomorphic diagonalization (`exists_local_holomorphic_diagonalization`), and
reduces to normal form on `U₀ = Metric.ball 0 (r / 2)` (`lemma1_normalForm_reduction`). -/
theorem normalForm_witness_n2 :
    let X : Set ℂ := Set.univ
    let S : Set ℂ := Metric.ball (0 : ℂ) 1
    let Y : Set (Fin 2 → ℂ) := {y : Fin 2 → ℂ | y 0 ≠ 0}
    let y₀ : Fin 2 → ℂ := ![1, 0]
    let F_an : ℂ × ℂ × (Fin 2 → ℂ) → Fin 2 → ℂ :=
      fun p ↦ ![(p.2.2 0)⁻¹ - (1 + p.1) + p.2.2 1 + p.2.1,
        2 * p.2.2 1 + p.1 * (p.2.2 0 - 1) + p.2.1]
    let F : ℕ → ℂ × (Fin 2 → ℂ) → Fin 2 → ℂ := fun k p ↦
      match k with
      | 0 => ![(p.2 0)⁻¹ - (1 + p.1) + p.2 1, 2 * p.2 1 + p.1 * (p.2 0 - 1)]
      | 1 => ![1, 1]
      | _ + 2 => 0
    let μ : Fin 2 → ℂ := ![-1, 2]
    Y ≠ Set.univ ∧
    IsSingularlyPerturbedSystem X S Y F_an F ∧
    IsRegularPoint X Y F 0 y₀ ∧
    ∃ (r : ℝ) (f₀ : ℂ → Fin 2 → ℂ) (P : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (lam : Fin 2 → ℂ → ℂ),
      0 < r ∧ Metric.ball (0 : ℂ) r ⊆ X ∧ f₀ 0 = y₀ ∧ (∀ i, lam i 0 = μ i) ∧
      ∃ r_y > (0 : ℝ),
        let U₀ : Set ℂ := Metric.ball (0 : ℂ) (r / 2)
        let Y_tilde : Set (Fin 2 → ℂ) := Metric.ball (0 : Fin 2 → ℂ) r_y
        IsSingularlyPerturbedSystem U₀ S Y_tilde
          (normalFormTransformAn F_an f₀ P) (normalFormTransformSer F f₀ P) ∧
        IsNormalForm U₀ Y_tilde (normalFormTransformSer F f₀ P) lam := by
  intro X S Y y₀ F_an F μ
  have hY_ne : Y ≠ Set.univ := fun h ↦ absurd (h.symm ▸ Set.mem_univ (0 : Fin 2 → ℂ)) (by simp [Y])
  have hS_cl : (0 : ℂ) ∈ closure (S \ {0}) := by
    rw [Metric.mem_closure_iff]; intro ε hε
    let δ : ℝ := min (ε / 2) (1 / 2); have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
    have hδ_lt : δ < 1 := (min_le_right _ (1 / 2)).trans_lt (by norm_num)
    refine ⟨(δ : ℂ), ⟨by simpa [S, Complex.norm_real, Real.norm_of_nonneg hδ.le] using hδ_lt,
      Complex.ofReal_ne_zero.mpr hδ.ne'⟩, ?_⟩
    rw [dist_zero_left, Complex.norm_real, Real.norm_of_nonneg hδ.le]
    exact (min_le_left _ _).trans_lt (half_lt_self hε)
  let p0 : (Fin 2 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0
  let p1 : (Fin 2 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1
  have hF_diff : ∀ k, DifferentiableOn ℂ (F k) (X ×ˢ Y)
    | 0 => by
      have hy0 := (p0.differentiable.comp differentiable_snd).differentiableOn (s := X ×ˢ Y)
      have hy1 := (p1.differentiable.comp differentiable_snd).differentiableOn (s := X ×ˢ Y)
      refine differentiableOn_pi.mpr fun i ↦ ?_; fin_cases i <;> dsimp [F]
      · exact ((hy0.inv fun _ hp ↦ hp.2).sub ((differentiableOn_const 1).add
          differentiableOn_fst)).add hy1
      · exact (hy1.const_mul 2).add (differentiableOn_fst.mul (hy0.sub (differentiableOn_const 1)))
    | 1 => differentiableOn_const _
    | _ + 2 => differentiableOn_const 0
  have hFan_eq : F_an = fun p ↦ F 0 (p.1, p.2.2) + p.2.1 • ![1, 1] := by
    ext p i; fin_cases i <;> simp [F_an, F]
  have hFan_diff : DifferentiableOn ℂ F_an (X ×ˢ (S ×ˢ Y)) := by
    rw [hFan_eq]
    have hmaps : Set.MapsTo (fun p : ℂ × ℂ × (Fin 2 → ℂ) ↦ (p.1, p.2.2))
        (X ×ˢ (S ×ˢ Y)) (X ×ˢ Y) := fun _ hp ↦ ⟨trivial, hp.2.2⟩
    have h1 : DifferentiableOn ℂ (fun p : ℂ × ℂ × (Fin 2 → ℂ) ↦ (p.1, p.2.2)) (X ×ˢ (S ×ˢ Y)) :=
      differentiableOn_fst.prodMk (differentiable_snd.comp differentiable_snd).differentiableOn
    let proj_h : ℂ × ℂ × (Fin 2 → ℂ) →L[ℂ] ℂ :=
      (ContinuousLinearMap.fst ℂ ℂ (Fin 2 → ℂ)).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × (Fin 2 → ℂ)))
    exact ((hF_diff 0).comp h1 hmaps).add
      (proj_h.differentiable.differentiableOn.smul (differentiableOn_const (![1, 1] : Fin 2 → ℂ)))
  have hAsymp : HasLocallyUniformAsymptoticExpansion X S Y F_an F := fun x₀ _ y₁ hy₁ ↦ by
    have hcb_Y : Metric.closedBall y₁ (‖y₁ 0‖ / 4) ⊆ Y := fun y hy ↦ norm_pos_iff.mp (by
      have hdist : ‖y₁ 0 - y 0‖ ≤ ‖y₁ 0‖ / 4 := (norm_le_pi_norm (y₁ - y) 0).trans
        (by simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hy)
      linarith [norm_sub_norm_le (y₁ 0) (y 0), norm_pos_iff.mpr hy₁])
    obtain ⟨B, hB⟩ := ((isCompact_closedBall x₀ 1).prod (isCompact_closedBall y₁
      (‖y₁ 0‖ / 4))).exists_bound_of_continuousOn ((hF_diff 0).continuousOn.mono fun _ hp ↦
        ⟨trivial, hcb_Y hp.2⟩)
    have hvec1 : ‖(![1, 1] : Fin 2 → ℂ)‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      fun i ↦ by fin_cases i <;> simp
    refine ⟨Metric.ball x₀ 1, Metric.ball y₁ (‖y₁ 0‖ / 4), Metric.isOpen_ball, Metric.isOpen_ball,
      subset_univ _, Metric.ball_subset_closedBall.trans hcb_Y, Metric.mem_ball_self one_pos,
      Metric.mem_ball_self (div_pos (norm_pos_iff.mpr hy₁) (by norm_num)), fun n ↦ ?_⟩
    rcases n with _ | _ | m
    · refine ⟨max B 0 + 1, by positivity, 1, one_pos, fun x hx y hy h _ hh ↦ ?_⟩
      simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, mul_one, hFan_eq]
      exact (norm_add_le _ _).trans (by
        rw [norm_smul]
        have hF0 := hB (x, y) ⟨Metric.ball_subset_closedBall hx, Metric.ball_subset_closedBall hy⟩
        have hsm := mul_le_mul hh.le hvec1 (norm_nonneg _) zero_le_one
        linarith [le_max_left B 0])
    · refine ⟨1, one_pos, 1, one_pos, fun x _ y _ h _ _ ↦ ?_⟩
      rw [show F_an (x, h, y) - ∑ k ∈ Finset.range 1, h ^ k • F k (x, y) = h • ![1, 1] by
        simp [hFan_eq], norm_smul, pow_one, mul_comm]
      exact mul_le_mul_of_nonneg_right hvec1 (norm_nonneg h)
    · refine ⟨1, one_pos, 1, one_pos, fun x _ y _ h _ _ ↦ ?_⟩
      rw [show F_an (x, h, y) - ∑ k ∈ Finset.range (m + 2), h ^ k • F k (x, y) = 0 by
        rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_eq_zero (fun k _ ↦ by
          simp [F] : ∀ k ∈ Finset.range m, h ^ (k + 1 + 1) • F (k + 1 + 1) (x, y) = 0),
          zero_add]; ext i; fin_cases i <;> simp [hFan_eq, F] <;> ring, norm_zero]; positivity
  have hY_open : IsOpen Y := isOpen_ne.preimage (continuous_apply 0)
  have hsys : IsSingularlyPerturbedSystem X S Y F_an F :=
    ⟨isOpen_univ, hY_open, Metric.isOpen_ball, hS_cl, hFan_diff, hF_diff, hAsymp⟩
  let J₀ : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) := ContinuousLinearMap.pi fun i : Fin 2 ↦
    match i with | ⟨0, _⟩ => -p0 + p1 | ⟨1, _⟩ => (2 : ℂ) • p1
  have hF0_fd : HasFDerivAt (fun y ↦ F 0 (0, y)) J₀ y₀ := hasFDerivAt_pi.mpr fun i ↦ match i with
    | ⟨0, _⟩ => by simpa [F, p0, p1, y₀] using (((hasDerivAt_inv
        (one_ne_zero : (1 : ℂ) ≠ 0)).comp_hasFDerivAt y₀ p0.hasFDerivAt).fun_sub
        (hasFDerivAt_const (1 + (0 : ℂ)) y₀)).fun_add p1.hasFDerivAt
    | ⟨1, _⟩ => by simpa [F, p1] using p1.hasFDerivAt.const_mul (2 : ℂ)
  have hJ₀_inv : (fderiv ℂ (fun y ↦ F 0 (0, y)) y₀).IsInvertible := by
    rw [hF0_fd.fderiv]
    refine ⟨{ toFun := J₀, invFun := fun w ↦ ![-w 0 + w 1 / 2, w 1 / 2],
              left_inv := fun v ↦ by ext i; fin_cases i <;> simp [J₀, p0, p1],
              right_inv := fun w ↦ by ext i; fin_cases i <;> simp [J₀, p0, p1]; ring,
              map_add' := map_add J₀, map_smul' := map_smul J₀, continuous_toFun := J₀.continuous,
              continuous_invFun := continuous_pi fun i ↦ match i with
                | ⟨0, _⟩ => (continuous_apply 0).neg.add ((continuous_apply 1).div_const 2)
                | ⟨1, _⟩ => (continuous_apply 1).div_const 2 }, by ext v i; rfl⟩
  have hreg : IsRegularPoint X Y F 0 y₀ :=
    ⟨trivial, one_ne_zero, by ext i; fin_cases i <;> simp [F, y₀], hJ₀_inv⟩
  let v₀ : Fin 2 → Fin 2 → ℂ := ![![1, 0], ![1, 3]]
  obtain ⟨r, f₀, P, lam, hr, hsub, hf₀_diff, hf₀_x₀, hf₀_mem, hf₀_zero, hJ_inv, hP_diff, hP_unit,
    hlam_diff, hlam_at, _, hdiag⟩ := exists_local_holomorphic_diagonalization isOpen_univ hY_open
      (hF_diff 0) hreg (μ := μ) (v₀ := v₀) (fun i j hij ↦ by fin_cases i <;> fin_cases j <;>
        first | exact absurd rfl hij | (dsimp [μ]; norm_num))
      (fun i h ↦ by have h0 := congrFun h 0; fin_cases i <;> dsimp [v₀] at h0 <;> norm_num at h0)
      (fun i ↦ by rw [hF0_fd.fderiv]; ext a; dsimp [v₀, μ]; fin_cases i <;> fin_cases a <;>
        simp [J₀, p0, p1]; norm_num)
  obtain ⟨r_y, hr_y, _, hsys_nf, hNF, _⟩ := lemma1_normalForm_reduction hsys Metric.isOpen_ball
    hsub hf₀_diff hf₀_mem hf₀_zero hJ_inv hP_diff hP_unit hlam_diff hdiag Metric.isOpen_ball
    ((isCompact_closedBall 0 (r / 2)).of_isClosed_subset isClosed_closure
      closure_ball_subset_closedBall)
    (closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball (half_lt_self hr)))
  exact ⟨hY_ne, hsys, hreg, r, f₀, P, lam, hr, hsub, hf₀_x₀, hlam_at, r_y, hr_y, hsys_nf, hNF⟩

end NonVacuityWitness

end Papers.arxiv_2201_04526
