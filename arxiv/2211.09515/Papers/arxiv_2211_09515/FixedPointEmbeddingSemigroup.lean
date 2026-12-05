module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allen G Hart, "Generalised
   Synchronisations, Embeddings, and Approximations for Continuous Time Reservoir Computers",
   arXiv:2211.09515, https://arxiv.org/abs/2211.09515. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.Topology.VectorBundle.Riemannian
public import Papers.arxiv_2211_09515.FixedPointEmbeddingWhitney
public import Papers.arxiv_2211_09515.LinearGS

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Fixed-Point Differential Semigroup, Complexification, and Bump Perturbations

Helper machinery for Theorem 4.6 (`\label{embedding_thm}`,
`elsarticle-template-num.tex:694-792`) of Allen G. Hart, *"Generalised Synchronisations,
Embeddings, and Approximations for Continuous Time Reservoir Computers"*, `arXiv:2211.09515`
(`CC BY 4.0`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `fixedPointDeriv`, `fixedPointDeriv_apply`, `fixedPointDeriv_zero`, `fixedPointDeriv_add`,
  `norm_fixedPointDeriv`, `mvfderiv_comp_mfderiv_fixedPoint`,
  `fixedPointDeriv_eq_exp_of_hasDerivAt`: differential semigroup of a flow at a fixed point and
  matrix-exponential representation `T_m φ^{-τ} = e^{-τ J_m}`.
- `rePartV`, `imPartV`, `exists_conjSymmetric_eigenbasis_and_real_dual`: conjugation-symmetric
  complex eigenbasis of `J_m` and existence of a real dual covector `ℓ` with `ℓ(v_j) = 1`.
- `isUnit_ofReal_add_smul_one`, `complexifyToFin`, `complexifyToFin_mvfderiv_linearGS_bump`,
  `exists_boundedC1Map_deriv_at_fixedPoint`: resolvent invertibility, bump-function realization,
  and evaluation `D (linearGS A C φ ψ)(m)(v_j) = (A + λ_j I)⁻¹ C`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped Bundle InnerProductSpace Manifold Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2211_09515

/-! ### 1. Fixed-Point Differential Semigroup and Exponential Representation -/

section FixedPointSemigroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private def tangentSpaceCastEq {x y : M} (h : x = y) :
    TangentSpace I x ≃L[ℝ] TangentSpace I y :=
  h ▸ ContinuousLinearEquiv.refl ℝ (TangentSpace I x)

private lemma tangentSpaceCastEq_rfl (x : M) :
    tangentSpaceCastEq I (rfl : x = x) = ContinuousLinearEquiv.refl ℝ (TangentSpace I x) := rfl

private lemma norm_tangentSpaceCastEq
    [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {x y : M} (h : x = y) (v : TangentSpace I x) :
    ‖tangentSpaceCastEq I h v‖ = ‖v‖ := by
  subst h; rfl

/-- Differential `T_m φ^t : T_m M →L[ℝ] T_m M` of a flow `φ` at a fixed point `m ∈ fixedPoints φ`,
canonically identified as an endomorphism of `TangentSpace I m`. -/
def fixedPointDeriv (φ : Flow ℝ M) {m : M} (hm : m ∈ fixedPoints φ) (t : ℝ) :
    TangentSpace I m →L[ℝ] TangentSpace I m :=
  (tangentSpaceCastEq I (mem_fixedPoints_iff.mp hm t)).toContinuousLinearMap.comp
    (mfderiv I I (φ t) m)

/-- Evaluation formula for `fixedPointDeriv` in terms of `Eq.ndrec` transport along `hm`. -/
theorem fixedPointDeriv_apply (φ : Flow ℝ M) {m : M} (hm : m ∈ fixedPoints φ) (t : ℝ)
    (v : TangentSpace I m) :
    fixedPointDeriv I φ hm t v = (mem_fixedPoints_iff.mp hm t) ▸ mfderiv I I (φ t) m v := by
  have haux : ∀ (q : M) (hq : q = m) (w : TangentSpace I q),
      tangentSpaceCastEq I hq w = hq ▸ w := by
    rintro q rfl w; rfl
  exact haux (φ t m) (mem_fixedPoints_iff.mp hm t) (mfderiv I I (φ t) m v)

/-- At `t = 0`, `fixedPointDeriv I φ hm 0 = 1`. -/
theorem fixedPointDeriv_zero (φ : Flow ℝ M) {m : M} (hm : m ∈ fixedPoints φ) :
    fixedPointDeriv I φ hm 0 = 1 := by
  have hφ0 : φ 0 = id := φ.map_zero
  have haux : ∀ (g : M → M) (hg : g = id) (hgm : g m = m),
      (tangentSpaceCastEq I hgm).toContinuousLinearMap.comp (mfderiv I I g m) = 1 := by
    rintro g rfl hgm
    rw [show hgm = rfl from rfl, tangentSpaceCastEq_rfl]
    ext1 v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.refl_apply, mfderiv_id, ContinuousLinearMap.coe_id',
      one_apply_eq_self, id_eq]
  exact haux (φ 0) hφ0 (mem_fixedPoints_iff.mp hm 0)

/-- One-parameter semigroup law:
`fixedPointDeriv I φ hm (s + t) = fixedPointDeriv I φ hm s * fixedPointDeriv I φ hm t`. -/
theorem fixedPointDeriv_add
    (φ : Flow ℝ M) (hφ : ∀ t : ℝ, ContMDiff I I 1 (φ t))
    {m : M} (hm : m ∈ fixedPoints φ) (s t : ℝ) :
    fixedPointDeriv I φ hm (s + t) =
      fixedPointDeriv I φ hm s * fixedPointDeriv I φ hm t := by
  have hm' : ∀ r : ℝ, φ r m = m := mem_fixedPoints_iff.mp hm
  have htransport : ∀ (q : M) (hq : q = m) (hq' : φ s q = m)
      (w : TangentSpace I q),
      tangentSpaceCastEq I hq' (mfderiv I I (φ s) q w) =
        tangentSpaceCastEq I (hm' s) (mfderiv I I (φ s) m (tangentSpaceCastEq I hq w)) := by
    rintro q rfl hq' w
    rw [tangentSpaceCastEq_rfl, ContinuousLinearEquiv.refl_apply]
  ext1 v
  change tangentSpaceCastEq I (hm' (s + t)) (mfderiv I I (φ (s + t)) m v) =
    tangentSpaceCastEq I (hm' s) (mfderiv I I (φ s) m
      (tangentSpaceCastEq I (hm' t) (mfderiv I I (φ t) m v)))
  have haux : ∀ (g : M → M) (hgm : g m = m), g = φ s ∘ φ t →
      tangentSpaceCastEq I hgm (mfderiv I I g m v) =
        tangentSpaceCastEq I (hm' s) (mfderiv I I (φ s) m
          (tangentSpaceCastEq I (hm' t) (mfderiv I I (φ t) m v))) := by
    rintro g hgm rfl
    rw [mfderiv_comp m ((hφ s _).mdifferentiableAt one_ne_zero)
      ((hφ t m).mdifferentiableAt one_ne_zero), ContinuousLinearMap.comp_apply]
    exact htransport (φ t m) (hm' t) hgm (mfderiv I I (φ t) m v)
  exact haux (φ (s + t)) (hm' (s + t)) (funext (φ.map_add s t))

/-- Operator norm identity `‖fixedPointDeriv I φ hm t‖ = ‖mfderiv I I (φ t) m‖` at a fixed
point `m`. -/
theorem norm_fixedPointDeriv [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (φ : Flow ℝ M) {m : M} (hm : m ∈ fixedPoints φ) (t : ℝ) :
    ‖fixedPointDeriv I φ hm t‖ = ‖mfderiv I I (φ t) m‖ := by
  have hm' : ∀ r : ℝ, φ r m = m := mem_fixedPoints_iff.mp hm
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    change ‖tangentSpaceCastEq I (hm' t) (mfderiv I I (φ t) m v)‖ ≤ _
    rw [norm_tangentSpaceCastEq]
    exact (mfderiv I I (φ t) m).le_opNorm v
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    rw [← norm_tangentSpaceCastEq I (hm' t) (mfderiv I I (φ t) m v)]
    exact (fixedPointDeriv I φ hm t).le_opNorm v

/-- Compatibility of `mvfderiv` composition along `φ (-τ)` at a fixed point `m`:
`mvfderiv I ω (φ (-τ) m) (mfderiv I I (φ (-τ)) m v) =
  mvfderiv I ω m (fixedPointDeriv I φ hm (-τ) v)`. -/
theorem mvfderiv_comp_mfderiv_fixedPoint {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ω : M → F) (φ : Flow ℝ M) {m : M} (hm : m ∈ fixedPoints φ) (τ : ℝ)
    (v : TangentSpace I m) :
    mvfderiv I ω (φ (-τ) m) (mfderiv I I (φ (-τ)) m v) =
      mvfderiv I ω m (fixedPointDeriv I φ hm (-τ) v) := by
  have hm' : ∀ r : ℝ, φ r m = m := mem_fixedPoints_iff.mp hm
  have haux : ∀ (q : M) (hq : q = m) (w : TangentSpace I q),
      mvfderiv I ω q w = mvfderiv I ω m (tangentSpaceCastEq I hq w) := by
    rintro q rfl w
    rw [tangentSpaceCastEq_rfl, ContinuousLinearEquiv.refl_apply]
  exact haux (φ (-τ) m) (hm' (-τ)) (mfderiv I I (φ (-τ)) m v)

/-- Exponential formula `fixedPointDeriv I φ hm t = NormedSpace.exp (t • J_m)` (`L751`) derived
from `HasDerivAt (fixedPointDeriv I φ hm) J_m 0`. -/
theorem fixedPointDeriv_eq_exp_of_hasDerivAt [FiniteDimensional ℝ E] [IsManifold I 1 M]
    [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (φ : Flow ℝ M) (hφ : ∀ t : ℝ, ContMDiff I I 1 (φ t))
    {m : M} (hm : m ∈ fixedPoints φ) {J_m : TangentSpace I m →L[ℝ] TangentSpace I m}
    (hJ : HasDerivAt (fixedPointDeriv I φ hm) J_m 0) (t : ℝ) :
    fixedPointDeriv I φ hm t = NormedSpace.exp (t • J_m) := by
  let : NormedAlgebra ℚ (TangentSpace I m →L[ℝ] TangentSpace I m) := .restrictScalars ℚ ℝ _
  have hF_deriv : ∀ s : ℝ,
      HasDerivAt (fixedPointDeriv I φ hm) (fixedPointDeriv I φ hm s * J_m) s := fun s ↦ by
    have hmul : HasDerivAt (fun h ↦ fixedPointDeriv I φ hm s * fixedPointDeriv I φ hm h)
        (fixedPointDeriv I φ hm s * J_m) 0 :=
      hJ.const_mul (fixedPointDeriv I φ hm s)
    have hshift : HasDerivAt (fun u : ℝ ↦ u - s) (1 : ℝ) s := by
      simpa using (hasDerivAt_id s).sub_const s
    have hcomp := hmul.scomp_of_eq s hshift (sub_self s).symm
    rw [one_smul] at hcomp
    refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)
    dsimp only [Function.comp_def]
    rw [← fixedPointDeriv_add I φ hφ hm s (u - s), add_sub_cancel]
  have hE_deriv : ∀ s : ℝ,
      HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((-u) • J_m))
        ((-1 : ℝ) • (J_m * NormedSpace.exp ((-s) • J_m))) s := fun s ↦
    (hasDerivAt_exp_smul_const' (𝕂 := ℝ) J_m (-s)).scomp s (hasDerivAt_id s).neg
  let G : ℝ → (TangentSpace I m →L[ℝ] TangentSpace I m) := fun s ↦
    fixedPointDeriv I φ hm s * NormedSpace.exp ((-s) • J_m)
  have hG_deriv : ∀ s : ℝ, HasDerivAt G 0 s := fun s ↦ by
    have hprod := (hF_deriv s).mul (hE_deriv s)
    have hzero : (fixedPointDeriv I φ hm s * J_m) * NormedSpace.exp ((-s) • J_m) +
        fixedPointDeriv I φ hm s * ((-1 : ℝ) • (J_m * NormedSpace.exp ((-s) • J_m))) = 0 := by
      rw [neg_one_smul, mul_neg, mul_assoc, add_neg_cancel]
    rwa [hzero] at hprod
  have hG_const : G t = G 0 := is_const_of_deriv_eq_zero
    (fun s ↦ (hG_deriv s).differentiableAt) (fun s ↦ (hG_deriv s).deriv) t 0
  have hG0 : G 0 = 1 := by simp [G, fixedPointDeriv_zero, NormedSpace.exp_zero]
  have hG_one : fixedPointDeriv I φ hm t * NormedSpace.exp ((-t) • J_m) = 1 := hG_const.trans hG0
  have hcomm : Commute ((-t) • J_m) (t • J_m) :=
    Commute.smul_left (Commute.smul_right (Commute.refl J_m) t) (-t)
  have hexp_inv : NormedSpace.exp ((-t) • J_m) * NormedSpace.exp (t • J_m) = 1 := by
    rw [← NormedSpace.exp_add_of_commute hcomm, ← add_smul, neg_add_cancel, zero_smul,
      NormedSpace.exp_zero]
  calc fixedPointDeriv I φ hm t
    _ = fixedPointDeriv I φ hm t *
          (NormedSpace.exp ((-t) • J_m) * NormedSpace.exp (t • J_m)) := by
        rw [hexp_inv, mul_one]
    _ = (fixedPointDeriv I φ hm t * NormedSpace.exp ((-t) • J_m)) *
          NormedSpace.exp (t • J_m) := by
        rw [mul_assoc]
    _ = NormedSpace.exp (t • J_m) := by rw [hG_one, one_mul]

end FixedPointSemigroup

/-! ### 2. Complexification, Conjugate-Symmetric Eigenbasis, and Bump Derivative -/

section ComplexificationAndBump

open TensorProduct

/-- Real part projection `ℂ ⊗[ℝ] V →ₗ[ℝ] V`. -/
def rePartV {V : Type*} [AddCommGroup V] [Module ℝ V] : ℂ ⊗[ℝ] V →ₗ[ℝ] V :=
  (TensorProduct.lid ℝ V).toLinearMap.comp (Complex.reLm.rTensor V)

/-- Imaginary part projection `ℂ ⊗[ℝ] V →ₗ[ℝ] V`. -/
def imPartV {V : Type*} [AddCommGroup V] [Module ℝ V] : ℂ ⊗[ℝ] V →ₗ[ℝ] V :=
  (TensorProduct.lid ℝ V).toLinearMap.comp (Complex.imLm.rTensor V)

/-- Pure-tensor evaluation of `rePartV`. -/
@[simp] theorem rePartV_tmul {V : Type*} [AddCommGroup V] [Module ℝ V] (z : ℂ) (v : V) :
    rePartV (z ⊗ₜ[ℝ] v) = z.re • v := by
  simp [rePartV, LinearMap.rTensor_tmul, Complex.reLm_coe]

/-- Pure-tensor evaluation of `imPartV`. -/
@[simp] theorem imPartV_tmul {V : Type*} [AddCommGroup V] [Module ℝ V] (z : ℂ) (v : V) :
    imPartV (z ⊗ₜ[ℝ] v) = z.im • v := by
  simp [imPartV, LinearMap.rTensor_tmul, Complex.imLm_coe]

private lemma rePartV_add_I_smul_imPartV {V : Type*} [AddCommGroup V] [Module ℝ V]
    (x : ℂ ⊗[ℝ] V) :
    (1 : ℂ) ⊗ₜ[ℝ] rePartV x + Complex.I ⊗ₜ[ℝ] imPartV x = x := by
  induction x using TensorProduct.inductionOn with
  | tmul z v =>
      rw [rePartV_tmul, imPartV_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul,
        ← TensorProduct.add_tmul]
      congr 1
      simpa only [smul_eq_mul, mul_one, Complex.real_smul] using Complex.re_add_im z
  | add x y hx hy =>
      rw [map_add, map_add, TensorProduct.tmul_add, TensorProduct.tmul_add]
      calc ((1 : ℂ) ⊗ₜ[ℝ] rePartV x + (1 : ℂ) ⊗ₜ[ℝ] rePartV y) +
            (Complex.I ⊗ₜ[ℝ] imPartV x + Complex.I ⊗ₜ[ℝ] imPartV y)
        _ = ((1 : ℂ) ⊗ₜ[ℝ] rePartV x + Complex.I ⊗ₜ[ℝ] imPartV x) +
              ((1 : ℂ) ⊗ₜ[ℝ] rePartV y + Complex.I ⊗ₜ[ℝ] imPartV y) := by abel
        _ = x + y := by rw [hx, hy]

private lemma rePartV_baseChange {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (T : V →ₗ[ℝ] W) (x : ℂ ⊗[ℝ] V) :
    rePartV (T.baseChange ℂ x) = T (rePartV x) := by
  induction x using TensorProduct.inductionOn with
  | tmul z v => simp [LinearMap.baseChange_tmul, rePartV_tmul]
  | add x y hx hy => simp [map_add, hx, hy]

private lemma imPartV_baseChange {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (T : V →ₗ[ℝ] W) (x : ℂ ⊗[ℝ] V) :
    imPartV (T.baseChange ℂ x) = T (imPartV x) := by
  induction x using TensorProduct.inductionOn with
  | tmul z v => simp [LinearMap.baseChange_tmul, imPartV_tmul]
  | add x y hx hy => simp [map_add, hx, hy]

private lemma rePartV_smul {V : Type*} [AddCommGroup V] [Module ℝ V] (z : ℂ)
    (x : ℂ ⊗[ℝ] V) :
    rePartV (z • x) = z.re • rePartV x - z.im • imPartV x := by
  induction x using TensorProduct.inductionOn with
  | tmul w v =>
      rw [TensorProduct.smul_tmul', smul_eq_mul, rePartV_tmul, rePartV_tmul, imPartV_tmul,
        Complex.mul_re, sub_smul, smul_smul, smul_smul]
  | add x y hx hy => simp [smul_add, map_add, hx, hy]; abel

private lemma imPartV_smul {V : Type*} [AddCommGroup V] [Module ℝ V] (z : ℂ)
    (x : ℂ ⊗[ℝ] V) :
    imPartV (z • x) = z.im • rePartV x + z.re • imPartV x := by
  induction x using TensorProduct.inductionOn with
  | tmul w v =>
      rw [TensorProduct.smul_tmul', smul_eq_mul, imPartV_tmul, rePartV_tmul, imPartV_tmul,
        Complex.mul_im, add_smul, smul_smul, smul_smul, add_comm]
  | add x y hx hy => simp [smul_add, map_add, hx, hy]; abel

private def conjV (V : Type*) [AddCommGroup V] [Module ℝ V] : ℂ ⊗[ℝ] V →ₗ[ℝ] ℂ ⊗[ℝ] V :=
  Complex.conjAe.toLinearMap.rTensor V

private lemma conjV_tmul {V : Type*} [AddCommGroup V] [Module ℝ V] (z : ℂ) (v : V) :
    conjV V (z ⊗ₜ[ℝ] v) = star z ⊗ₜ[ℝ] v := rfl

private lemma conjV_conjV {V : Type*} [AddCommGroup V] [Module ℝ V] (x : ℂ ⊗[ℝ] V) :
    conjV V (conjV V x) = x := by
  induction x using TensorProduct.inductionOn with
  | tmul z v => simp [conjV_tmul]
  | add x y hx hy => simp [map_add, hx, hy]

private lemma conjV_smul {V : Type*} [AddCommGroup V] [Module ℝ V] (z : ℂ) (x : ℂ ⊗[ℝ] V) :
    conjV V (z • x) = star z • conjV V x := by
  induction x using TensorProduct.inductionOn with
  | tmul w v => simp only [TensorProduct.smul_tmul', smul_eq_mul, conjV_tmul, star_mul']
  | add x y hx hy => simp [smul_add, map_add, hx, hy]

private lemma conjV_baseChange {V : Type*} [AddCommGroup V] [Module ℝ V] (T : V →ₗ[ℝ] V)
    (x : ℂ ⊗[ℝ] V) :
    conjV V (T.baseChange ℂ x) = T.baseChange ℂ (conjV V x) := by
  induction x using TensorProduct.inductionOn with
  | tmul z v => simp [LinearMap.baseChange_tmul, conjV_tmul]
  | add x y hx hy => simp [map_add, hx, hy]

/-- Given a finite-dimensional real vector space `V` and a linear endomorphism `J : V →ₗ[ℝ] V`
whose complexification has `q = finrank ℝ V` distinct eigenvalues `lam j`, there exists a
conjugation-symmetric complex eigenbasis `v` of `ℂ ⊗[ℝ] V` and a **real** continuous linear
functional `ℓ : V →L[ℝ] ℝ` whose complexification evaluates to `1` on every `v j`. -/
theorem exists_conjSymmetric_eigenbasis_and_real_dual
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (J : V →ₗ[ℝ] V) {lam : Fin (Module.finrank ℝ V) → ℂ} (hlam_inj : Function.Injective lam)
    (hlam_eig : ∀ j, Module.End.HasEigenvalue (J.baseChange ℂ) (lam j)) :
    ∃ (v : Module.Basis (Fin (Module.finrank ℝ V)) ℂ (ℂ ⊗[ℝ] V))
      (ℓ : V →L[ℝ] ℝ),
      (∀ j, Module.End.HasEigenvector (J.baseChange ℂ) (lam j) (v j)) ∧
      (∀ j, (ℓ (rePartV (v j)) : ℂ) + Complex.I * (ℓ (imPartV (v j)) : ℂ) = 1) := by
  classical
  let q := Module.finrank ℝ V
  let Jc : Module.End ℂ (ℂ ⊗[ℝ] V) := J.baseChange ℂ
  have := Module.Finite.of_basis ((Module.finBasis ℝ V).baseChange ℂ)
  have hfin_C : Module.finrank ℂ (ℂ ⊗[ℝ] V) = q := Module.finrank_baseChange (R := ℂ) (S := ℝ)
  have heig_conj : ∀ {μ : ℂ}, Module.End.HasEigenvalue Jc μ →
      Module.End.HasEigenvalue Jc (star μ) := fun {μ} hμ ↦ by
    obtain ⟨x, hx_eig, hx_ne⟩ := hμ.exists_hasEigenvector
    refine Module.End.hasEigenvalue_of_hasEigenvector
      (x := conjV V x) ⟨Module.End.mem_eigenspace_iff.mpr ?_, fun h0 ↦ ?_⟩
    · rw [← conjV_baseChange, Module.End.mem_eigenspace_iff.mp hx_eig, conjV_smul]
    · exact hx_ne (by rw [← conjV_conjV x, h0, map_zero])
  have heig_range : ∀ {μ : ℂ}, Module.End.HasEigenvalue Jc μ → ∃ j : Fin q, lam j = μ :=
    fun {μ} hμ ↦ by
      by_contra hnot
      push Not at hnot
      let u0 : Fin q → ℂ ⊗[ℝ] V := fun j ↦ (hlam_eig j).exists_hasEigenvector.choose
      let u1 : ℂ ⊗[ℝ] V := hμ.exists_hasEigenvector.choose
      let μ' : Option (Fin q) → ℂ := Option.elim' μ lam
      let u' : Option (Fin q) → ℂ ⊗[ℝ] V := Option.elim' u1 u0
      have hμ'_inj : Function.Injective μ' := by
        rintro (_ | j) (_ | k) hjk
        · rfl
        · exact False.elim (hnot k hjk.symm)
        · exact False.elim (hnot j hjk)
        · exact congrArg some (hlam_inj hjk)
      have hli : LinearIndependent ℂ u' :=
        Module.End.eigenvectors_linearIndependent' Jc μ' hμ'_inj u'
          fun | none => hμ.exists_hasEigenvector.choose_spec
              | some j => (hlam_eig j).exists_hasEigenvector.choose_spec
      have hcard := hli.fintype_card_le_finrank
      simp only [Fintype.card_option, Fintype.card_fin, hfin_C] at hcard
      omega
  let σ : Fin q → Fin q := fun j ↦ (heig_range (heig_conj (hlam_eig j))).choose
  have hlam_σ : ∀ j, lam (σ j) = star (lam j) :=
    fun j ↦ (heig_range (heig_conj (hlam_eig j))).choose_spec
  have hσ_idem : ∀ j, σ (σ j) = j := fun j ↦
    hlam_inj (by rw [hlam_σ, hlam_σ, star_star])
  let pick : Fin q → ℂ ⊗[ℝ] V := fun j ↦ (hlam_eig j).exists_hasEigenvector.choose
  have hpick_spec : ∀ j, Module.End.HasEigenvector Jc (lam j) (pick j) :=
    fun j ↦ (hlam_eig j).exists_hasEigenvector.choose_spec
  let vfun : Fin q → ℂ ⊗[ℝ] V := fun j ↦
    if σ j = j then
      let x := pick j
      if x + conjV V x ≠ 0 then x + conjV V x else Complex.I • (x - conjV V x)
    else if j < σ j then pick j
    else conjV V (pick (σ j))
  have hv_eig : ∀ j, Module.End.HasEigenvector Jc (lam j) (vfun j) := fun j ↦ by
    dsimp only [vfun]
    split_ifs with hjj hpos hlt
    · have hconj_lam : star (lam j) = lam j := by rw [← hlam_σ j, hjj]
      have hx_eig : Jc (pick j) = lam j • pick j := (hpick_spec j).apply_eq_smul
      have hcx_eig : Jc (conjV V (pick j)) = lam j • conjV V (pick j) := by
        rw [← conjV_baseChange, hx_eig, conjV_smul, hconj_lam]
      exact ⟨Module.End.mem_eigenspace_iff.mpr (by rw [map_add, hx_eig, hcx_eig, smul_add]), hpos⟩
    · have hconj_lam : star (lam j) = lam j := by rw [← hlam_σ j, hjj]
      have hx_eig : Jc (pick j) = lam j • pick j := (hpick_spec j).apply_eq_smul
      have hcx_eig : Jc (conjV V (pick j)) = lam j • conjV V (pick j) := by
        rw [← conjV_baseChange, hx_eig, conjV_smul, hconj_lam]
      have hne : Complex.I • (pick j - conjV V (pick j)) ≠ 0 := fun h0 ↦ by
        have hdiff : pick j - conjV V (pick j) = 0 := by
          have := congrArg (fun y : ℂ ⊗[ℝ] V ↦ (-Complex.I) • y) h0
          simpa [smul_smul] using this
        have hadd0 : pick j + conjV V (pick j) = 0 := not_ne_iff.mp hpos
        have h2 : (2 : ℂ) • pick j = 0 := by
          calc (2 : ℂ) • pick j =
                (pick j + conjV V (pick j)) + (pick j - conjV V (pick j)) := by
                rw [two_smul]; abel
            _ = 0 := by rw [hadd0, hdiff, add_zero]
        have hx0 : pick j = 0 := (smul_eq_zero.mp h2).resolve_left (by norm_num)
        exact (hpick_spec j).2 hx0
      exact ⟨Module.End.mem_eigenspace_iff.mpr (by
        rw [map_smul, map_sub, hx_eig, hcx_eig, ← smul_sub, smul_comm]), hne⟩
    · exact hpick_spec j
    · have hne : conjV V (pick (σ j)) ≠ 0 := fun h0 ↦
        (hpick_spec (σ j)).2 (by rw [← conjV_conjV (pick (σ j)), h0, map_zero])
      refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, hne⟩
      rw [← conjV_baseChange, (hpick_spec (σ j)).apply_eq_smul, conjV_smul, hlam_σ j, star_star]
  have hv_conj : ∀ j, conjV V (vfun j) = vfun (σ j) := fun j ↦ by
    by_cases hjj : σ j = j
    · have hvj : vfun j = if pick j + conjV V (pick j) ≠ 0 then
          pick j + conjV V (pick j) else Complex.I • (pick j - conjV V (pick j)) := by
        simp only [vfun, hjj, ↓reduceIte]
      rw [hjj, hvj]
      split_ifs with hpos
      · simp only [map_add, conjV_conjV]; rw [add_comm]
      · rw [conjV_smul, map_sub, conjV_conjV, Complex.star_def, Complex.conj_I, neg_smul,
          ← smul_neg, neg_sub]
    · rcases lt_trichotomy j (σ j) with hlt | heq | hgt
      · simp only [vfun, hjj, hlt, hσ_idem, hlt.ne, hlt.asymm, ↓reduceIte]
      · exact absurd heq.symm hjj
      · simp only [vfun, hjj, hgt.asymm, hσ_idem, hgt.ne', hgt, conjV_conjV, ↓reduceIte]
  have hv_li : LinearIndependent ℂ vfun :=
    Module.End.eigenvectors_linearIndependent' Jc lam hlam_inj vfun hv_eig
  let bV : Module.Basis (Fin q) ℂ (ℂ ⊗[ℝ] V) :=
    basisOfLinearIndependentOfCardEqFinrank' vfun hv_li (by simp [hfin_C])
  let wC : ℂ ⊗[ℝ] V →ₗ[ℂ] ℂ := bV.constr ℂ (fun _ ↦ (1 : ℂ))
  have hwC_v : ∀ j, wC (vfun j) = 1 := fun j ↦ by
    have hb : bV j = vfun j := congrFun
      (coe_basisOfLinearIndependentOfCardEqFinrank' vfun hv_li (by simp [hfin_C])) j
    rw [← hb]; exact bV.constr_basis ℂ (fun _ ↦ (1 : ℂ)) j
  let wC' : ℂ ⊗[ℝ] V →ₗ[ℂ] ℂ :=
    { toFun := fun x ↦ star (wC (conjV V x))
      map_add' := fun x y ↦ by simp
      map_smul' := fun z x ↦ by
        simp only [conjV_smul, map_smul, smul_eq_mul, star_mul', star_star, RingHom.id_apply] }
  have hwC'_eq : wC' = wC := bV.ext fun j ↦ by
    have hb : bV j = vfun j := congrFun
      (coe_basisOfLinearIndependentOfCardEqFinrank' vfun hv_li (by simp [hfin_C])) j
    rw [hb]
    change star (wC (conjV V (vfun j))) = wC (vfun j)
    rw [hv_conj j, hwC_v (σ j), hwC_v j, star_one]
  let ℓ_lin : V →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦ (wC ((1 : ℂ) ⊗ₜ[ℝ] u)).re
      map_add' := fun u₁ u₂ ↦ by simp [TensorProduct.tmul_add]
      map_smul' := fun r u ↦ by
        have h : (1 : ℂ) ⊗ₜ[ℝ] (r • u) = (r : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] u) := by
          rw [← TensorProduct.smul_tmul, Complex.real_smul, ← smul_eq_mul,
            TensorProduct.smul_tmul']
        rw [h, map_smul, smul_eq_mul, Complex.re_ofReal_mul]; rfl }
  have hℓ_coe : ∀ u : V, (ℓ_lin u : ℂ) = wC ((1 : ℂ) ⊗ₜ[ℝ] u) := fun u ↦ by
    have hconj : star (wC ((1 : ℂ) ⊗ₜ[ℝ] u)) = wC ((1 : ℂ) ⊗ₜ[ℝ] u) := by
      have := LinearMap.congr_fun hwC'_eq ((1 : ℂ) ⊗ₜ[ℝ] u)
      simpa [wC', conjV_tmul] using this
    exact Complex.ext rfl ((Complex.conj_eq_iff_im.mp hconj).symm)
  refine ⟨bV, ℓ_lin.toContinuousLinearMap, fun j ↦ ?_, fun j ↦ ?_⟩
  · have hb : bV j = vfun j := congrFun
      (coe_basisOfLinearIndependentOfCardEqFinrank' vfun hv_li (by simp [hfin_C])) j
    rw [hb]; exact hv_eig j
  · have hb : bV j = vfun j := congrFun
      (coe_basisOfLinearIndependentOfCardEqFinrank' vfun hv_li (by simp [hfin_C])) j
    rw [hb]
    change (ℓ_lin (rePartV (vfun j)) : ℂ) + Complex.I * (ℓ_lin (imPartV (vfun j)) : ℂ) = 1
    rw [hℓ_coe, hℓ_coe, ← smul_eq_mul, ← map_smul, ← map_add]
    have hdecomp : (1 : ℂ) ⊗ₜ[ℝ] rePartV (vfun j) +
        Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] imPartV (vfun j)) = vfun j := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      exact rePartV_add_I_smul_imPartV (vfun j)
    rw [hdecomp, hwC_v j]

private lemma exp_smul_baseChange_hasEigenvector
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (J : V →L[ℝ] V) {lam : ℂ} {x : ℂ ⊗[ℝ] V}
    (hx : (J.toLinearMap.baseChange ℂ) x = lam • x) (s : ℝ) :
    ((NormedSpace.exp (s • J)).toLinearMap.baseChange ℂ) x =
      Complex.exp ((s : ℂ) * lam) • x := by
  let : NormedAlgebra ℚ (V →L[ℝ] V) := .restrictScalars ℚ ℝ _
  let u₁ := rePartV x
  let u₂ := imPartV x
  let Φ : ℂ →ₗ[ℝ] V × V :=
    { toFun := fun z ↦ (rePartV (z • x), imPartV (z • x))
      map_add' := fun z₁ z₂ ↦ by ext <;> simp [add_smul, map_add]
      map_smul' := fun r z ↦ by
        have h : (r • z) • x = r • (z • x) := smul_assoc r z x
        ext <;> simp only [h, map_smul] <;> rfl }
  have hΦ_cont : Continuous Φ := Φ.continuous_of_finiteDimensional
  have hpow : ∀ n : ℕ, ((J.toLinearMap.baseChange ℂ) ^ n) x = lam ^ n • x := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hx, smul_smul, pow_succ', mul_comm]
  have hterm : ∀ n : ℕ,
      (((n.factorial : ℝ)⁻¹ • ((s • J) ^ n)) u₁,
        ((n.factorial : ℝ)⁻¹ • ((s • J) ^ n)) u₂) =
        Φ ((n.factorial : ℂ)⁻¹ • ((s : ℂ) * lam) ^ n) := fun n ↦ by
    let φ : Module.End ℝ V →ₐ[ℝ] Module.End ℂ (ℂ ⊗[ℝ] V) := Module.End.baseChangeHom ℝ ℂ V
    have hφ_apply : ∀ T : V →L[ℝ] V, (φ T.toLinearMap) x = (T.toLinearMap.baseChange ℂ) x :=
      fun _ ↦ rfl
    have hLHS : (((n.factorial : ℝ)⁻¹ • ((s • J) ^ n)).toLinearMap.baseChange ℂ) x =
        ((n.factorial : ℂ)⁻¹ • ((s : ℂ) * lam) ^ n) • x := by
      have hlin : ((n.factorial : ℝ)⁻¹ • ((s • J) ^ n)).toLinearMap =
          (n.factorial : ℝ)⁻¹ • (s ^ n • (J.toLinearMap ^ n)) := by
        rw [ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.toLinearMap_pow,
          ContinuousLinearMap.toLinearMap_smul, smul_pow]
      rw [← hφ_apply, hlin, map_smul, map_smul, map_pow]
      change (n.factorial : ℝ)⁻¹ • (s ^ n • (((J.toLinearMap.baseChange ℂ) ^ n) x)) = _
      rw [hpow n, ← smul_assoc (s ^ n), ← smul_assoc (n.factorial : ℝ)⁻¹]
      congr 1
      simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast,
        Complex.ofReal_pow, mul_pow]
      ring
    ext1
    · calc (((n.factorial : ℝ)⁻¹ • ((s • J) ^ n)) u₁)
        _ = rePartV (((n.factorial : ℝ)⁻¹ • ((s • J) ^ n)).toLinearMap.baseChange ℂ x) :=
            (rePartV_baseChange _ x).symm
        _ = (Φ ((n.factorial : ℂ)⁻¹ • ((s : ℂ) * lam) ^ n)).1 := by rw [hLHS]; rfl
    · calc (((n.factorial : ℝ)⁻¹ • ((s • J) ^ n)) u₂)
        _ = imPartV (((n.factorial : ℝ)⁻¹ • ((s • J) ^ n)).toLinearMap.baseChange ℂ x) :=
            (imPartV_baseChange _ x).symm
        _ = (Φ ((n.factorial : ℂ)⁻¹ • ((s : ℂ) * lam) ^ n)).2 := by rw [hLHS]; rfl
  let ev : (V →L[ℝ] V) →L[ℝ] V × V :=
    (ContinuousLinearMap.apply ℝ V u₁).prod (ContinuousLinearMap.apply ℝ V u₂)
  have hhas_sum1 : HasSum
      (fun n : ℕ ↦
        (((n.factorial : ℝ)⁻¹ • ((s • J) ^ n)) u₁,
          ((n.factorial : ℝ)⁻¹ • ((s • J) ^ n)) u₂))
      ((NormedSpace.exp (s • J)) u₁, (NormedSpace.exp (s • J)) u₂) :=
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (s • J)).mapL ev
  have hhas_sum2 : HasSum
      (fun n : ℕ ↦ Φ ((n.factorial : ℂ)⁻¹ • ((s : ℂ) * lam) ^ n))
      (Φ (Complex.exp ((s : ℂ) * lam))) := by
    have hC := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((s : ℂ) * lam)
    rw [← Complex.exp_eq_exp_ℂ] at hC
    exact hC.mapL ⟨Φ, hΦ_cont⟩
  have heq_pair : ((NormedSpace.exp (s • J)) u₁, (NormedSpace.exp (s • J)) u₂) =
      Φ (Complex.exp ((s : ℂ) * lam)) := by
    refine hhas_sum1.unique ?_
    simpa only [hterm] using hhas_sum2
  have hre : rePartV (((NormedSpace.exp (s • J)).toLinearMap.baseChange ℂ) x) =
      rePartV (Complex.exp ((s : ℂ) * lam) • x) := by
    rw [rePartV_baseChange]
    exact congrArg Prod.fst heq_pair
  have him : imPartV (((NormedSpace.exp (s • J)).toLinearMap.baseChange ℂ) x) =
      imPartV (Complex.exp ((s : ℂ) * lam) • x) := by
    rw [imPartV_baseChange]
    exact congrArg Prod.snd heq_pair
  rw [← rePartV_add_I_smul_imPartV (((NormedSpace.exp (s • J)).toLinearMap.baseChange ℂ) x),
    ← rePartV_add_I_smul_imPartV (Complex.exp ((s : ℂ) * lam) • x), hre, him]

private lemma neg_re_le_of_exp_bound
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (J : V →L[ℝ] V) {lam : ℂ} {x : ℂ ⊗[ℝ] V} (hx : x ≠ 0)
    (hxe : (J.toLinearMap.baseChange ℂ) x = lam • x) {K α : ℝ} (hK : 0 < K)
    (hbd : ∀ τ ≥ 0, ‖NormedSpace.exp ((-τ) • J)‖ ≤ K * Real.exp (τ * α)) :
    -lam.re ≤ α := by
  let u₁ := rePartV x
  let u₂ := imPartV x
  have hu_pos : 0 < ‖u₁‖ ^ 2 + ‖u₂‖ ^ 2 := by
    by_contra hle
    push Not at hle
    have hsq1 : ‖u₁‖ ^ 2 ≤ 0 := by linarith [sq_nonneg ‖u₂‖]
    have hsq2 : ‖u₂‖ ^ 2 ≤ 0 := by linarith [sq_nonneg ‖u₁‖]
    have h1 : ‖u₁‖ = 0 := sq_eq_zero_iff.mp (le_antisymm hsq1 (sq_nonneg _))
    have h2 : ‖u₂‖ = 0 := sq_eq_zero_iff.mp (le_antisymm hsq2 (sq_nonneg _))
    have hu1 : u₁ = 0 := norm_eq_zero.mp h1
    have hu2 : u₂ = 0 := norm_eq_zero.mp h2
    exact hx (by rw [← rePartV_add_I_smul_imPartV x]; simp [u₁, u₂, hu1, hu2])
  have hstep : ∀ τ ≥ 0, Real.exp (2 * τ * (-lam.re - α)) ≤ K ^ 2 := fun τ hτ ↦ by
    let Eτ := NormedSpace.exp ((-τ) • J)
    let z := Complex.exp (((-τ : ℝ) : ℂ) * lam)
    have hbc := exp_smul_baseChange_hasEigenvector J hxe (-τ)
    have hE1 : Eτ u₁ = z.re • u₁ - z.im • u₂ := by
      have h := congrArg rePartV hbc
      rw [rePartV_baseChange, rePartV_smul] at h
      simpa only [ContinuousLinearMap.coe_coe, Eτ, z, u₁, u₂, Complex.ofReal_neg] using h
    have hE2 : Eτ u₂ = z.im • u₁ + z.re • u₂ := by
      have h := congrArg imPartV hbc
      rw [imPartV_baseChange, imPartV_smul] at h
      simpa only [ContinuousLinearMap.coe_coe, Eτ, z, u₁, u₂, Complex.ofReal_neg] using h
    have hnorm_sq : ‖Eτ u₁‖ ^ 2 + ‖Eτ u₂‖ ^ 2 =
        (z.re ^ 2 + z.im ^ 2) * (‖u₁‖ ^ 2 + ‖u₂‖ ^ 2) := by
      simp only [hE1, hE2, norm_sub_sq_real, norm_add_sq_real, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs, inner_smul_left, inner_smul_right, conj_trivial]
      ring
    have hz_norm : z.re ^ 2 + z.im ^ 2 = Real.exp (-2 * τ * lam.re) := by
      have h1 : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [h1, show z = Complex.exp (((-τ : ℝ) : ℂ) * lam) from rfl, Complex.norm_exp,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        ← Real.exp_nat_mul]
      congr 1; ring
    have hE_le : ‖Eτ u₁‖ ^ 2 + ‖Eτ u₂‖ ^ 2 ≤
        (K * Real.exp (τ * α)) ^ 2 * (‖u₁‖ ^ 2 + ‖u₂‖ ^ 2) := by
      have h1 : ‖Eτ u₁‖ ≤ (K * Real.exp (τ * α)) * ‖u₁‖ :=
        (Eτ.le_opNorm u₁).trans (mul_le_mul_of_nonneg_right (hbd τ hτ) (norm_nonneg _))
      have h2 : ‖Eτ u₂‖ ≤ (K * Real.exp (τ * α)) * ‖u₂‖ :=
        (Eτ.le_opNorm u₂).trans (mul_le_mul_of_nonneg_right (hbd τ hτ) (norm_nonneg _))
      have hs1 : ‖Eτ u₁‖ ^ 2 ≤ ((K * Real.exp (τ * α)) * ‖u₁‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      have hs2 : ‖Eτ u₂‖ ^ 2 ≤ ((K * Real.exp (τ * α)) * ‖u₂‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h2 2
      nlinarith
    rw [hnorm_sq, hz_norm] at hE_le
    have hexp_le : Real.exp (-2 * τ * lam.re) ≤ (K * Real.exp (τ * α)) ^ 2 :=
      le_of_mul_le_mul_right hE_le hu_pos
    have hrew : (K * Real.exp (τ * α)) ^ 2 = K ^ 2 * Real.exp (2 * τ * α) := by
      rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
    rw [hrew] at hexp_le
    calc Real.exp (2 * τ * (-lam.re - α))
      _ = Real.exp (-2 * τ * lam.re) * Real.exp (-(2 * τ * α)) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ (K ^ 2 * Real.exp (2 * τ * α)) * Real.exp (-(2 * τ * α)) :=
          mul_le_mul_of_nonneg_right hexp_le (Real.exp_pos _).le
      _ = K ^ 2 := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  by_contra hlt
  push Not at hlt
  have hdiff_pos : 0 < -lam.re - α := sub_pos.mpr hlt
  let τ : ℝ := max (Real.log (K ^ 2 + 1) / (2 * (-lam.re - α))) 0
  have hτ0 : 0 ≤ τ := le_max_right _ _
  have hlog_le : Real.log (K ^ 2 + 1) ≤ 2 * τ * (-lam.re - α) := by
    have h1 : Real.log (K ^ 2 + 1) / (2 * (-lam.re - α)) ≤ τ := le_max_left _ _
    have h2 : 0 < 2 * (-lam.re - α) := by positivity
    calc Real.log (K ^ 2 + 1)
      _ = (Real.log (K ^ 2 + 1) / (2 * (-lam.re - α))) * (2 * (-lam.re - α)) := by field_simp
      _ ≤ τ * (2 * (-lam.re - α)) := mul_le_mul_of_nonneg_right h1 h2.le
      _ = 2 * τ * (-lam.re - α) := by ring
  have hcontra : K ^ 2 + 1 ≤ K ^ 2 := by
    calc K ^ 2 + 1 = Real.exp (Real.log (K ^ 2 + 1)) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp (2 * τ * (-lam.re - α)) := Real.exp_le_exp.mpr hlog_le
      _ ≤ K ^ 2 := hstep τ hτ0
  linarith

/-- Whenever `A` is positive definite and `0 < λ_min(A) + lam.re`, the shifted matrix
`A.map Complex.ofReal + lam • 1` is invertible (`IsUnit`). -/
theorem isUnit_ofReal_add_smul_one {N : ℕ} [NeZero N]
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef) {lam : ℂ}
    (hlam : 0 < hA.isHermitian.minEigenvalue + lam.re) :
    IsUnit (A.map Complex.ofReal + lam • 1) := by
  refine Matrix.mulVec_injective_iff_isUnit.mp
    ((injective_iff_map_eq_zero (A.map Complex.ofReal + lam • 1).mulVecLin).mpr fun y hy ↦ ?_)
  let yRe : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun k ↦ (y k).re)
  let yIm : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun k ↦ (y k).im)
  have hzero : star y ⬝ᵥ ((A.map Complex.ofReal + lam • 1) *ᵥ y) = 0 := by
    rw [Matrix.mulVecLin_apply] at hy
    rw [hy, dotProduct_zero]
  have hre_A : (star y ⬝ᵥ (A.map Complex.ofReal *ᵥ y)).re =
      ⟪yRe, A.toEuclideanLin yRe⟫_ℝ + ⟪yIm, A.toEuclideanLin yIm⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Complex.re_sum, Pi.star_apply,
      Complex.star_def, Matrix.toLpLin_apply, star_trivial, yRe, yIm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add,
      Complex.re_sum, Complex.im_sum]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero]
    ring
  have hre_I : (star y ⬝ᵥ ((lam • (1 : Matrix (Fin N) (Fin N) ℂ)) *ᵥ y)).re =
      lam.re * (‖yRe‖ ^ 2 + ‖yIm‖ ^ 2) := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re]
    have hdot_re : (star y ⬝ᵥ y).re = ‖yRe‖ ^ 2 + ‖yIm‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, dotProduct, Complex.re_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Pi.star_apply, Complex.star_def, Complex.mul_re, Complex.conj_re,
        Complex.conj_im, neg_mul, sub_neg_eq_add, Real.norm_eq_abs, sq_abs, yRe, yIm]
      ring
    have hdot_im : (star y ⬝ᵥ y).im = 0 := by
      rw [dotProduct, Complex.im_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp only [Pi.star_apply, Complex.star_def, Complex.mul_im, Complex.conj_re,
        Complex.conj_im, neg_mul]
      ring
    rw [hdot_re, hdot_im, mul_zero, sub_zero]
  have hre_total : (star y ⬝ᵥ ((A.map Complex.ofReal + lam • 1) *ᵥ y)).re =
      (star y ⬝ᵥ (A.map Complex.ofReal *ᵥ y)).re +
        (star y ⬝ᵥ ((lam • (1 : Matrix (Fin N) (Fin N) ℂ)) *ᵥ y)).re := by
    rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re]
  have hnorm_le : (hA.isHermitian.minEigenvalue + lam.re) * (‖yRe‖ ^ 2 + ‖yIm‖ ^ 2) ≤ 0 := by
    have h1 := hA.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner yRe
    have h2 := hA.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner yIm
    simp only [RCLike.re_to_real] at h1 h2
    have h0 := congrArg Complex.re hzero
    rw [hre_total, hre_A, hre_I, Complex.zero_re] at h0
    nlinarith
  have hsq_nonpos : ‖yRe‖ ^ 2 + ‖yIm‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hnorm_le hlam
  have hsq1 : ‖yRe‖ ^ 2 ≤ 0 := by linarith [sq_nonneg ‖yIm‖]
  have hsq2 : ‖yIm‖ ^ 2 ≤ 0 := by linarith [sq_nonneg ‖yRe‖]
  have hre0 : yRe = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq1 (sq_nonneg _)))
  have him0 : yIm = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq2 (sq_nonneg _)))
  ext k
  have hk1 := congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v.ofLp k) hre0
  have hk2 := congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v.ofLp k) him0
  exact Complex.ext (by simpa [yRe] using hk1) (by simpa [yIm] using hk2)

/-- Complexification of a real linear map `V →ₗ[ℝ] EuclideanSpace ℝ (Fin N)` to a complex linear
map `ℂ ⊗[ℝ] V →ₗ[ℂ] (Fin N → ℂ)`. -/
def complexifyToFin {V : Type*} [AddCommGroup V] [Module ℝ V] {N : ℕ}
    (L : V →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) : ℂ ⊗[ℝ] V →ₗ[ℂ] (Fin N → ℂ) :=
  AlgebraTensorModule.lift
    { toFun := fun z ↦
        { toFun := fun v k ↦ z * ((L v).ofLp k : ℂ)
          map_add' := fun u v ↦ by ext k; simp [mul_add]
          map_smul' := fun r v ↦ by
            ext k
            simp only [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
              RingHom.id_apply, Complex.ofReal_mul, Complex.real_smul]
            ring }
      map_add' := fun z₁ z₂ ↦ by ext v k; simp [add_mul]
      map_smul' := fun z₁ z₂ ↦ by ext v k; simp [smul_eq_mul, mul_assoc] }

/-- Pure-tensor evaluation of `complexifyToFin`. -/
@[simp] theorem complexifyToFin_tmul {V : Type*} [AddCommGroup V] [Module ℝ V] {N : ℕ}
    (L : V →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) (z : ℂ) (v : V) (k : Fin N) :
    complexifyToFin L (z ⊗ₜ[ℝ] v) k = z * ((L v).ofLp k : ℂ) := by rfl

private lemma complexifyToFin_eq_re_im {V : Type*} [AddCommGroup V] [Module ℝ V] {N : ℕ}
    (L : V →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) (x : ℂ ⊗[ℝ] V) (k : Fin N) :
    complexifyToFin L x k =
      ((L (rePartV x)).ofLp k : ℂ) + Complex.I * ((L (imPartV x)).ofLp k : ℂ) := by
  calc complexifyToFin L x k
    _ = complexifyToFin L ((1 : ℂ) ⊗ₜ[ℝ] rePartV x + Complex.I ⊗ₜ[ℝ] imPartV x) k := by
        rw [rePartV_add_I_smul_imPartV]
    _ = ((L (rePartV x)).ofLp k : ℂ) + Complex.I * ((L (imPartV x)).ofLp k : ℂ) := by
        simp [map_add, complexifyToFin_tmul]

/-- Linearity of `complexifyToFin` under `L₁ + ε • L₂`. -/
theorem complexifyToFin_add_smul {V : Type*} [AddCommGroup V] [Module ℝ V] {N : ℕ}
    (L₁ L₂ : V →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) (ε : ℝ) (x : ℂ ⊗[ℝ] V) :
    complexifyToFin (L₁ + ε • L₂) x =
      complexifyToFin L₁ x + (ε : ℂ) • complexifyToFin L₂ x := by
  ext k
  simp only [complexifyToFin_eq_re_im, LinearMap.add_apply, LinearMap.smul_apply,
    WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Complex.ofReal_add, Complex.ofReal_mul]
  ring

/-- Injectivity of `L : V →ₗ[ℝ] EuclideanSpace ℝ (Fin N)` follows from `ℂ`-linear independence of
the images of a complex basis of `ℂ ⊗[ℝ] V` under `complexifyToFin L`. -/
theorem injective_of_linearIndependent_complexifyToFin
    {V : Type*} [AddCommGroup V] [Module ℝ V] {N q : ℕ}
    {L : V →ₗ[ℝ] EuclideanSpace ℝ (Fin N)}
    (b : Module.Basis (Fin q) ℂ (ℂ ⊗[ℝ] V))
    (hli : LinearIndependent ℂ (fun j ↦ complexifyToFin L (b j))) :
    Function.Injective L := by
  refine (injective_iff_map_eq_zero L).mpr fun v hv ↦ ?_
  have hC0 : complexifyToFin L ((1 : ℂ) ⊗ₜ[ℝ] v) = 0 := by
    ext k; simp [complexifyToFin_tmul, hv]
  have hrep : (1 : ℂ) ⊗ₜ[ℝ] v = ∑ j : Fin q, (b.repr ((1 : ℂ) ⊗ₜ[ℝ] v) j) • b j :=
    (b.sum_repr _).symm
  rw [hrep, map_sum] at hC0
  simp only [map_smul] at hC0
  have hc : ∀ j : Fin q, b.repr ((1 : ℂ) ⊗ₜ[ℝ] v) j = 0 :=
    (Fintype.linearIndependent_iff.mp hli) _ hC0
  have ht0 : (1 : ℂ) ⊗ₜ[ℝ] v = 0 := by rw [hrep]; simp [hc]
  have hre := congrArg rePartV ht0
  simpa [rePartV_tmul] using hre

/-- Exact complexified derivative evaluation (`L759-764`) for a bump observable `ψ` with
`mvfderiv I ψ m = ℓ`: when `x` is a `lam`-eigenvector of `J_m` normalized by `ℓ(x) = 1`,
`complexifyToFin (mvfderiv I (linearGS A C φ ψ) m) x = (A + lam I)⁻¹ C`. -/
theorem complexifyToFin_mvfderiv_linearGS_bump
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [BoundarylessManifold I M]
    [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {N : ℕ} [NeZero N] {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef)
    (C : EuclideanSpace ℝ (Fin N)) (φ : Flow ℝ M) (hφ : ∀ t : ℝ, ContMDiff I I 1 (φ t))
    {c K : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hK : 0 < K)
    (hφ_bound : ∀ t ≥ 0, ∀ m : M,
      ‖mfderiv I I (φ (-t)) m‖ ≤ K * Real.exp (t * (c * hA.isHermitian.minEigenvalue)))
    {m : M} (hm : m ∈ fixedPoints φ)
    {J_m : TangentSpace I m →L[ℝ] TangentSpace I m}
    (hJ : HasDerivAt (fixedPointDeriv I φ hm) J_m 0)
    {ψ : BoundedC1Map I M ℝ} {ℓ : TangentSpace I m →L[ℝ] ℝ}
    (hψ_deriv : mvfderiv I (ψ : M → ℝ) m = ℓ)
    {lam : ℂ} {x : ℂ ⊗[ℝ] TangentSpace I m} (hx : x ≠ 0)
    (hxe : (J_m.toLinearMap.baseChange ℂ) x = lam • x)
    (hℓx : (ℓ (rePartV x) : ℂ) + Complex.I * (ℓ (imPartV x) : ℂ) = 1) :
    complexifyToFin (mvfderiv I (linearGS A C φ ψ) m).toLinearMap x =
      (A.map Complex.ofReal + lam • 1)⁻¹ *ᵥ (fun k ↦ (C.ofLp k : ℂ)) := by
  have hm' : ∀ r : ℝ, φ r m = m := mem_fixedPoints_iff.mp hm
  have hbd_J : ∀ τ ≥ 0, ‖NormedSpace.exp ((-τ) • J_m)‖ ≤
      K * Real.exp (τ * (c * hA.isHermitian.minEigenvalue)) := fun τ hτ ↦ by
    rw [← fixedPointDeriv_eq_exp_of_hasDerivAt I φ hφ hm hJ (-τ), norm_fixedPointDeriv]
    exact hφ_bound τ hτ m
  have hneg_re : -lam.re ≤ c * hA.isHermitian.minEigenvalue :=
    neg_re_le_of_exp_bound J_m hx hxe hK hbd_J
  have hpos_eig : 0 < hA.isHermitian.minEigenvalue + lam.re := by
    have hσ := hA.minEigenvalue_pos
    have hc1 : 0 < 1 - c := sub_pos.mpr hc.2
    linarith [mul_pos hc1 hσ]
  have hunit : IsUnit (A.map Complex.ofReal + lam • 1) := isUnit_ofReal_add_smul_one hA hpos_eig
  have hdet : IsUnit (A.map Complex.ofReal + lam • 1).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hψ_bdd : ∃ B₀ : ℝ, ∀ p : M, |ψ p| ≤ B₀ :=
    ⟨ψ.normC0, fun p ↦ by simpa only [Real.norm_eq_abs] using ψ.norm_apply_le_normC0 p⟩
  have hψ'_bdd : ∃ B₁ : ℝ, ∀ p : M, ‖mvfderiv I (ψ : M → ℝ) p‖ ≤ B₁ :=
    ⟨ψ.normC1, ψ.norm_mvfderiv_le_normC1⟩
  have hint_mfd := integrableOn_mvfderiv_linearGS hA C φ hφ ψ.contMDiff hc hK hφ_bound
    hψ_bdd hψ'_bdd m
  have heval_u : ∀ u : TangentSpace I m,
      mvfderiv I (linearGS A C φ ψ) m u = ∫ τ in Set.Ici (0 : ℝ),
        (ℓ (NormedSpace.exp ((-τ) • J_m) u)) • (NormedSpace.exp ((-τ) • A)).toEuclideanLin C :=
    fun u ↦ by
      rw [mvfderiv_linearGS_eq hA C φ hφ ψ.contMDiff hc hK hφ_bound hψ_bdd hψ'_bdd m,
        ContinuousLinearMap.integral_apply hint_mfd u]
      refine setIntegral_congr_fun measurableSet_Ici fun τ _ ↦ ?_
      simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply]
      rw [mvfderiv_comp_mfderiv_fixedPoint I (ψ : M → ℝ) φ hm,
        fixedPointDeriv_eq_exp_of_hasDerivAt I φ hφ hm hJ (-τ), hψ_deriv]
  let u₁ := rePartV x
  let u₂ := imPartV x
  have hint_u : ∀ u : TangentSpace I m, IntegrableOn (fun τ : ℝ ↦
      (ℓ (NormedSpace.exp ((-τ) • J_m) u)) • (NormedSpace.exp ((-τ) • A)).toEuclideanLin C)
      (Set.Ici 0) := fun u ↦ by
    refine IntegrableOn.congr_fun (hint_mfd.apply_continuousLinearMap u)
      (fun τ _ ↦ ?_) measurableSet_Ici
    simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply]
    rw [mvfderiv_comp_mfderiv_fixedPoint I (ψ : M → ℝ) φ hm,
      fixedPointDeriv_eq_exp_of_hasDerivAt I φ hφ hm hJ (-τ), hψ_deriv]
  let M_j : Matrix (Fin N) (Fin N) ℂ := A.map Complex.ofReal + lam • 1
  let C_c : Fin N → ℂ := fun k ↦ (C.ofLp k : ℂ)
  let : NormedAlgebra ℚ (Matrix (Fin N) (Fin N) ℝ) := .restrictScalars ℚ ℝ _
  let : NormedAlgebra ℚ (Matrix (Fin N) (Fin N) ℂ) := .restrictScalars ℚ ℝ _
  have hofReal_cont : Continuous (Complex.ofRealHom.mapMatrix :
      Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℂ) := by
    let f : Matrix (Fin N) (Fin N) ℝ →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ :=
      { toFun := Complex.ofRealHom.mapMatrix
        map_add' := fun X Y ↦ by ext i j; simp
        map_smul' := fun r X ↦ by ext i j; simp }
    exact f.continuous_of_finiteDimensional
  have hexp_mulVec : ∀ τ : ℝ, (NormedSpace.exp ((-τ) • M_j)) *ᵥ C_c =
      Complex.exp (((-τ : ℝ) : ℂ) * lam) •
        (fun k ↦ (((NormedSpace.exp ((-τ) • A)).toEuclideanLin C).ofLp k : ℂ)) := fun τ ↦ by
    have hA_map : Complex.ofRealHom.mapMatrix (NormedSpace.exp ((-τ) • A)) =
        NormedSpace.exp ((((-τ : ℝ) : ℂ)) • A.map Complex.ofReal) := by
      rw [NormedSpace.map_exp _ hofReal_cont]
      congr 1; ext i j; simp
    have hlam_exp : Complex.exp (((-τ : ℝ) : ℂ) * lam) • (1 : Matrix (Fin N) (Fin N) ℂ) =
        NormedSpace.exp (((((-τ : ℝ) : ℂ) * lam)) • (1 : Matrix (Fin N) (Fin N) ℂ)) := by
      rw [← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one,
        Complex.exp_eq_exp_ℂ, NormedSpace.algebraMap_exp_comm]
    have hcomm : Commute ((((-τ : ℝ) : ℂ) * lam) • (1 : Matrix (Fin N) (Fin N) ℂ))
        (((-τ : ℝ) : ℂ) • A.map Complex.ofReal) :=
      Commute.smul_left (Commute.smul_right (Commute.one_left _) _) _
    have hsum : ((((-τ : ℝ) : ℂ) * lam) • (1 : Matrix (Fin N) (Fin N) ℂ)) +
        (((-τ : ℝ) : ℂ) • A.map Complex.ofReal) = (-τ) • M_j := by
      ext i j
      simp only [M_j, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply,
        smul_eq_mul, Complex.real_smul, Complex.ofReal_neg]
      ring
    have hexp_prod : (NormedSpace.exp (((((-τ : ℝ) : ℂ) * lam)) •
          (1 : Matrix (Fin N) (Fin N) ℂ))) *
        NormedSpace.exp ((((-τ : ℝ) : ℂ)) • A.map Complex.ofReal) =
        NormedSpace.exp ((-τ) • M_j) := by
      rw [← NormedSpace.exp_add_of_commute hcomm, hsum]
    rw [← hexp_prod, ← hlam_exp, ← hA_map, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec]
    congr 1
    ext k
    simp [Matrix.mulVec, dotProduct, C_c, Matrix.toLpLin_apply]
  have hℓ_exp : ∀ τ : ℝ,
      (ℓ (NormedSpace.exp ((-τ) • J_m) u₁) : ℂ) +
        Complex.I * (ℓ (NormedSpace.exp ((-τ) • J_m) u₂) : ℂ) =
      Complex.exp (((-τ : ℝ) : ℂ) * lam) := fun τ ↦ by
    have hbc := exp_smul_baseChange_hasEigenvector J_m hxe (-τ)
    let z := Complex.exp (((-τ : ℝ) : ℂ) * lam)
    have hE1 : NormedSpace.exp ((-τ) • J_m) u₁ = z.re • u₁ - z.im • u₂ := by
      have h := congrArg rePartV hbc
      rw [rePartV_baseChange, rePartV_smul] at h
      simpa only [ContinuousLinearMap.coe_coe, z, u₁, u₂, Complex.ofReal_neg] using h
    have hE2 : NormedSpace.exp ((-τ) • J_m) u₂ = z.im • u₁ + z.re • u₂ := by
      have h := congrArg imPartV hbc
      rw [imPartV_baseChange, imPartV_smul] at h
      simpa only [ContinuousLinearMap.coe_coe, z, u₁, u₂, Complex.ofReal_neg] using h
    rw [hE1, hE2, map_sub, map_add, map_smul, map_smul, map_smul, map_smul]
    simp only [smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul]
    calc ((z.re : ℂ) * (ℓ u₁ : ℂ) - (z.im : ℂ) * (ℓ u₂ : ℂ)) +
          Complex.I * ((z.im : ℂ) * (ℓ u₁ : ℂ) + (z.re : ℂ) * (ℓ u₂ : ℂ))
      _ = ((z.re : ℂ) + (z.im : ℂ) * Complex.I) *
            ((ℓ u₁ : ℂ) + Complex.I * (ℓ u₂ : ℂ)) := by
          ring_nf; rw [Complex.I_sq]; ring
      _ = z * 1 := by rw [Complex.re_add_im z, hℓx]
      _ = z := mul_one z
  have hint_mat : IntegrableOn (fun τ : ℝ ↦ (NormedSpace.exp ((-τ) • M_j)) *ᵥ C_c)
      (Set.Ici 0) := by
    have hcont : Continuous (fun τ : ℝ ↦ (NormedSpace.exp ((-τ) • M_j)) *ᵥ C_c) := by
      have h1 : Continuous (fun τ : ℝ ↦ NormedSpace.exp ((-τ) • M_j)) :=
        (differentiable_exp_smul_const ℝ M_j).continuous.comp continuous_neg
      exact continuous_pi fun i ↦ by fun_prop
    refine integrableOn_Ici_of_norm_le (hcont.aestronglyMeasurable)
      ((integrableOn_exp_neg_mul_Ici hpos_eig).const_mul ‖C‖) fun τ hτ ↦ ?_
    rw [hexp_mulVec τ, pi_norm_le_iff_of_nonneg (by positivity)]
    intro k
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_exp, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.norm_real]
    have hcomp : ‖((NormedSpace.exp ((-τ) • A)).toEuclideanLin C).ofLp k‖ ≤
        Real.exp (-τ * hA.isHermitian.minEigenvalue) * ‖C‖ :=
      (PiLp.norm_apply_le _ k).trans (norm_exp_neg_smul_toEuclideanLin_le hA.isHermitian hτ C)
    calc Real.exp (-τ * lam.re) * ‖((NormedSpace.exp ((-τ) • A)).toEuclideanLin C).ofLp k‖
      _ ≤ Real.exp (-τ * lam.re) * (Real.exp (-τ * hA.isHermitian.minEigenvalue) * ‖C‖) :=
          mul_le_mul_of_nonneg_left hcomp (Real.exp_pos _).le
      _ = ‖C‖ * Real.exp (-(hA.isHermitian.minEigenvalue + lam.re) * τ) := by
          rw [← mul_assoc, ← Real.exp_add, mul_comm _ ‖C‖]; congr 2; ring
  have hftc : ∫ τ in Set.Ici (0 : ℝ), (NormedSpace.exp ((-τ) • M_j)) *ᵥ C_c = M_j⁻¹ *ᵥ C_c := by
    let mulCLM : Matrix (Fin N) (Fin N) ℂ →L[ℝ] (Fin N → ℂ) :=
      { toFun := fun X ↦ X *ᵥ C_c
        map_add' := fun X Y ↦ Matrix.add_mulVec X Y C_c
        map_smul' := fun r X ↦ by
          ext i
          simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Complex.real_smul,
            Pi.smul_apply, Finset.mul_sum, mul_assoc, RingHom.id_apply]
        cont := continuous_pi fun i ↦ by fun_prop }
    let negInvCLM : (Fin N → ℂ) →L[ℝ] (Fin N → ℂ) :=
      { toFun := fun v ↦ -(M_j⁻¹ *ᵥ v)
        map_add' := fun u v ↦ by rw [Matrix.mulVec_add, neg_add]
        map_smul' := fun r v ↦ by
          ext i
          simp only [Pi.neg_apply, Pi.smul_apply, Complex.real_smul, Matrix.mulVec_smul,
            smul_neg, RingHom.id_apply]
        cont := (continuous_pi fun i ↦ by fun_prop).neg }
    let G : ℝ → (Fin N → ℂ) := fun τ ↦ negInvCLM (mulCLM (NormedSpace.exp ((-τ) • M_j)))
    have hG_deriv : ∀ τ : ℝ, HasDerivAt G ((NormedSpace.exp ((-τ) • M_j)) *ᵥ C_c) τ := fun τ ↦ by
      have hexp := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) M_j (-τ)).scomp τ (hasDerivAt_id τ).neg
      have hd := negInvCLM.hasFDerivAt.comp_hasDerivAt τ
        (mulCLM.hasFDerivAt.comp_hasDerivAt τ hexp)
      dsimp only [Function.comp_def] at hd
      refine hd.congr_deriv ?_
      change -(M_j⁻¹ *ᵥ (((-1 : ℝ) • (M_j * NormedSpace.exp ((-τ) • M_j))) *ᵥ C_c)) =
        (NormedSpace.exp ((-τ) • M_j)) *ᵥ C_c
      rw [neg_one_smul, Matrix.neg_mulVec, Matrix.mulVec_neg, neg_neg, Matrix.mulVec_mulVec,
        ← Matrix.mul_assoc, Matrix.nonsing_inv_mul M_j hdet, Matrix.one_mul]
    have hG_tend : Tendsto G atTop (𝓝 0) := by
      have hexp0 : Tendsto (fun τ : ℝ ↦ (NormedSpace.exp ((-τ) • M_j)) *ᵥ C_c) atTop (𝓝 0) := by
        refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
        have hmul : Tendsto (fun τ : ℝ ↦ -(hA.isHermitian.minEigenvalue + lam.re) * τ)
            atTop atBot :=
          tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hpos_eig)
        have h0 : Tendsto (fun τ : ℝ ↦
            ‖C‖ * Real.exp (-(hA.isHermitian.minEigenvalue + lam.re) * τ)) atTop (𝓝 0) := by
          simpa only [Function.comp_def, mul_zero] using
            (Real.tendsto_exp_atBot.comp hmul).const_mul ‖C‖
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
          (Eventually.of_forall fun _ ↦ norm_nonneg _)
          ((eventually_ge_atTop 0).mono fun τ hτ ↦ ?_)
        rw [hexp_mulVec τ, pi_norm_le_iff_of_nonneg (by positivity)]
        intro k
        rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_exp,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.norm_real]
        have hcomp : ‖((NormedSpace.exp ((-τ) • A)).toEuclideanLin C).ofLp k‖ ≤
            Real.exp (-τ * hA.isHermitian.minEigenvalue) * ‖C‖ :=
          (PiLp.norm_apply_le _ k).trans (norm_exp_neg_smul_toEuclideanLin_le hA.isHermitian hτ C)
        calc Real.exp (-τ * lam.re) * ‖((NormedSpace.exp ((-τ) • A)).toEuclideanLin C).ofLp k‖
          _ ≤ Real.exp (-τ * lam.re) * (Real.exp (-τ * hA.isHermitian.minEigenvalue) * ‖C‖) :=
              mul_le_mul_of_nonneg_left hcomp (Real.exp_pos _).le
          _ = ‖C‖ * Real.exp (-(hA.isHermitian.minEigenvalue + lam.re) * τ) := by
              rw [← mul_assoc, ← Real.exp_add, mul_comm _ ‖C‖]; congr 2; ring
      simpa only [G, mulCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
        Function.comp_def, map_zero] using
        (negInvCLM.continuous.continuousAt (x := 0)).tendsto.comp hexp0
    rw [integral_Ici_eq_integral_Ioi,
      integral_Ioi_of_hasDerivAt_of_tendsto' (fun τ _ ↦ hG_deriv τ)
        (hint_mat.mono_set Set.Ioi_subset_Ici_self) hG_tend]
    simp [G, negInvCLM, mulCLM, NormedSpace.exp_zero]
  ext k
  rw [complexifyToFin_eq_re_im, ← hftc]
  let coord : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) k).comp
      (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).toContinuousLinearMap
  have hcoord1 : ((mvfderiv I (linearGS A C φ ψ) m u₁).ofLp k : ℂ) =
      ∫ τ in Set.Ici (0 : ℝ), ((ℓ (NormedSpace.exp ((-τ) • J_m) u₁) : ℂ) *
        (((NormedSpace.exp ((-τ) • A)).toEuclideanLin C).ofLp k : ℂ)) := by
    change Complex.ofRealCLM (coord (mvfderiv I (linearGS A C φ ψ) m u₁)) = _
    rw [heval_u u₁, ← coord.integral_comp_comm (hint_u u₁),
      ← Complex.ofRealCLM.integral_comp_comm (coord.integrable_comp (hint_u u₁))]
    refine setIntegral_congr_fun measurableSet_Ici fun τ _ ↦ ?_
    simp [coord, Complex.ofRealCLM_apply]
  have hcoord2 : ((mvfderiv I (linearGS A C φ ψ) m u₂).ofLp k : ℂ) =
      ∫ τ in Set.Ici (0 : ℝ), ((ℓ (NormedSpace.exp ((-τ) • J_m) u₂) : ℂ) *
        (((NormedSpace.exp ((-τ) • A)).toEuclideanLin C).ofLp k : ℂ)) := by
    change Complex.ofRealCLM (coord (mvfderiv I (linearGS A C φ ψ) m u₂)) = _
    rw [heval_u u₂, ← coord.integral_comp_comm (hint_u u₂),
      ← Complex.ofRealCLM.integral_comp_comm (coord.integrable_comp (hint_u u₂))]
    refine setIntegral_congr_fun measurableSet_Ici fun τ _ ↦ ?_
    simp [coord, Complex.ofRealCLM_apply]
  have hint_c1 : IntegrableOn (fun τ : ℝ ↦ ((ℓ (NormedSpace.exp ((-τ) • J_m) u₁) : ℂ) *
      (((NormedSpace.exp ((-τ) • A)).toEuclideanLin C).ofLp k : ℂ))) (Set.Ici 0) :=
    IntegrableOn.congr_fun
      (Complex.ofRealCLM.integrable_comp (coord.integrable_comp (hint_u u₁)))
      (fun τ _ ↦ by simp [coord, Complex.ofRealCLM_apply]) measurableSet_Ici
  have hint_c2 : IntegrableOn (fun τ : ℝ ↦ ((ℓ (NormedSpace.exp ((-τ) • J_m) u₂) : ℂ) *
      (((NormedSpace.exp ((-τ) • A)).toEuclideanLin C).ofLp k : ℂ))) (Set.Ici 0) :=
    IntegrableOn.congr_fun
      (Complex.ofRealCLM.integrable_comp (coord.integrable_comp (hint_u u₂)))
      (fun τ _ ↦ by simp [coord, Complex.ofRealCLM_apply]) measurableSet_Ici
  have hproj_int : (∫ τ in Set.Ici (0 : ℝ), (NormedSpace.exp ((-τ) • M_j)) *ᵥ C_c) k =
      ∫ τ in Set.Ici (0 : ℝ), ((NormedSpace.exp ((-τ) • M_j)) *ᵥ C_c) k := by
    let p_k : (Fin N → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj (R := ℝ) k
    change p_k (∫ τ in Set.Ici (0 : ℝ), (NormedSpace.exp ((-τ) • M_j)) *ᵥ C_c) = _
    exact (p_k.integral_comp_comm hint_mat).symm
  change ((mvfderiv I (linearGS A C φ ψ) m u₁).ofLp k : ℂ) +
      Complex.I * ((mvfderiv I (linearGS A C φ ψ) m u₂).ofLp k : ℂ) =
    (∫ τ in Set.Ici (0 : ℝ), (NormedSpace.exp ((-τ) • M_j)) *ᵥ C_c) k
  rw [hcoord1, hcoord2, hproj_int, ← integral_const_mul,
    ← integral_add hint_c1 (hint_c2.const_mul Complex.I)]
  refine setIntegral_congr_fun measurableSet_Ici fun τ _ ↦ ?_
  rw [hexp_mulVec τ]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← hℓ_exp τ]
  ring

/-- Existence of a compactly supported smooth bump perturbation `ψ : BoundedC1Map I M ℝ`
vanishing at `m₀`, having `mvfderiv I ψ m₀ = ℓ`, and vanishing identically in a neighborhood of
every other point `m' ∈ S \ {m₀}`. -/
theorem exists_boundedC1Map_deriv_at_fixedPoint
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
    [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {S : Set M} (hS : S.Finite) {m₀ : M} (_hm₀ : m₀ ∈ S) (ℓ : TangentSpace I m₀ →L[ℝ] ℝ) :
    ∃ ψ : BoundedC1Map I M ℝ,
      ψ m₀ = 0 ∧
      mvfderiv I (ψ : M → ℝ) m₀ = ℓ ∧
      ∀ m' ∈ S, m' ≠ m₀ → ψ =ᶠ[𝓝 m'] (0 : M → ℝ) := by
  have hS_closed : IsClosed (S \ {m₀}) := (hS.subset Set.sdiff_subset).isClosed
  have hnhds : (chartAt H m₀).source ∩ (S \ {m₀})ᶜ ∈ 𝓝 m₀ :=
    inter_mem (chart_source_mem_nhds H m₀)
      (hS_closed.isOpen_compl.mem_nhds fun h ↦ h.2 rfl)
  obtain ⟨ρ, -, hρ_supp⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) m₀).mem_iff.mp hnhds
  let ℓ_E : E →L[ℝ] ℝ := ℓ.comp (tangentSpaceCastModel I m₀).symm.toContinuousLinearMap
  let g : M → ℝ := fun x ↦ ℓ_E (extChartAt I m₀ x - extChartAt I m₀ m₀)
  have hg_cinf : ContMDiffOn I 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) g (chartAt H m₀).source := by
    have hsub : ContMDiffOn I 𝓘(ℝ, E) ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun x ↦ extChartAt I m₀ x - extChartAt I m₀ m₀) (chartAt H m₀).source :=
      (contMDiffOn_extChartAt (I := I) (x := m₀)).sub contMDiffOn_const
    exact ℓ_E.contDiff.contMDiff.comp_contMDiffOn hsub
  let ψ_fun : M → ℝ := fun x ↦ ρ x • g x
  have hψ_cinf : ContMDiff I 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) ψ_fun :=
    ρ.contMDiff_smul hg_cinf
  have hψ_c1 : ContMDiff I 𝓘(ℝ) 1 ψ_fun := hψ_cinf.of_le (by simp)
  have hψ_supp : HasCompactSupport ψ_fun :=
    HasCompactSupport.of_support_subset_isCompact ρ.hasCompactSupport.isCompact
      ((subset_tsupport ψ_fun).trans (tsupport_smul_subset_left _ _))
  let ψ : BoundedC1Map I M ℝ := BoundedC1Map.ofHasCompactSupport hψ_c1 hψ_supp
  refine ⟨ψ, ?_, ?_, ?_⟩
  · change ρ m₀ • g m₀ = 0
    simp [g]
  · have hev : (ψ : M → ℝ) =ᶠ[𝓝 m₀] g := by
      filter_upwards [ρ.eventuallyEq_one] with x hx
      change ρ x • g x = g x
      rw [hx, Pi.one_apply, one_smul]
    rw [hev.mvfderiv_eq]
    ext1 v
    have hdiff : MDifferentiableAt I 𝓘(ℝ, E)
        (fun x ↦ extChartAt I m₀ x - extChartAt I m₀ m₀) m₀ :=
      (mdifferentiableAt_extChartAt (mem_chart_source H m₀)).sub (mdifferentiableAt_const)
    have hcomp := ℓ_E.mvfderiv_comp_apply hdiff v
    change mvfderiv I (ℓ_E ∘ fun x ↦ extChartAt I m₀ x - extChartAt I m₀ m₀) m₀ v = ℓ v
    rw [hcomp, mvfderiv_fun_sub (mdifferentiableAt_extChartAt (mem_chart_source H m₀))
        mdifferentiableAt_const]
    have hconst : mvfderiv I (fun _ : M ↦ extChartAt I m₀ m₀) m₀ v = 0 := by
      rw [mvfderiv_apply_eq_mfderiv_apply, mfderiv_const]; rfl
    have hext : mvfderiv I (extChartAt I m₀) m₀ v = (v : E) :=
      TauCeti.mvfderiv_apply_of_eventuallyEq_extChartAt EventuallyEq.rfl v
    rw [sub_apply, hconst, sub_zero, hext]
    rfl
  · intro m' hm' hne
    have hm'_not : m' ∉ tsupport ρ := fun hmem ↦ (hρ_supp hmem).2 ⟨hm', hne⟩
    have hm'_not_ψ : m' ∉ tsupport (ψ : M → ℝ) :=
      fun hmem ↦ hm'_not (tsupport_smul_subset_left (ρ : M → ℝ) g hmem)
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hm'_not_ψ] with y hy
    exact image_eq_zero_of_notMem_tsupport hy

end ComplexificationAndBump

end Papers.arxiv_2211_09515
