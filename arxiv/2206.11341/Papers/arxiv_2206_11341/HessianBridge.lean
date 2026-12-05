module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armand Jordana, Bilal Hammoud, Justin
   Carpentier, Ludovic Righetti, "Stagewise Newton Method for Dynamic Game Control with
   Imperfect State Observation", arXiv:2206.11341 (v1), https://arxiv.org/abs/2206.11341v1, DOI:
   https://doi.org/10.1109/LCSYS.2022.3184657. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_11341.Derivatives
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Second-Order Fréchet Derivative Bridge and Global Newton Linear System

Formalizes the second-order Fréchet derivative (Hessian) bridge for `trajObjective` and proves
the exact equivalence between the stagewise block linear system `IsNewtonLinearSystemSolution`
and the global Fréchet Newton equation `fderiv ℝ (fderiv ℝ J) z p = -fderiv ℝ J z` from
Section III-C (`method.tex`) of `arXiv:2206.11341v1`.

## Main declarations

- `Papers.arxiv_2206_11341.hessian_trajObjective_eq_blockHessAction`:
  exact equality of `fderiv ℝ (fderiv ℝ (trajObjective ...)) z p w` with the block dot-product
  of `(blockHessActionX, blockHessActionU)` under `C^2` regularity.
- `Papers.arxiv_2206_11341.isNewtonLinearSystemSolution_iff_fderiv_hessian`:
  equivalence between `IsNewtonLinearSystemSolution` and the global Fréchet Newton equation
  `fderiv ℝ (fderiv ℝ (trajObjective ...)) z p = -fderiv ℝ (trajObjective ...) z`.

## Source correspondence

- `method.tex:42-65`:
  `hessian_trajObjective_eq_blockHessAction`,
  `isNewtonLinearSystemSolution_iff_fderiv_hessian`.

## Formalization Notes

See `Papers/arxiv_2206_11341/Derivatives.lean` and `README.md#formalization-notes` for the
minus-sign repair in Equation `(6)` (`∇² J p = -∇ J`) and the exact terminal block Hessian
`termHessXXAug` when `t = T`.
-/

public section

open Filter Finset Matrix
open scoped Matrix Topology ContDiff

namespace Papers.arxiv_2206_11341

section CoordinateSecondOrderHelpers

private lemma dotProduct_transpose_mulVec' {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin m → ℝ) (y : Fin n → ℝ) :
    x ⬝ᵥ (A *ᵥ y) = (Aᵀ *ᵥ x) ⬝ᵥ y := by
  rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, dotProduct_comm]

private lemma pi_eq_sum_single {n : ℕ} (v : Fin n → ℝ) :
    v = ∑ a : Fin n, v a • Pi.single a (1 : ℝ) := by
  ext i
  simp [Finset.sum_apply, Pi.single_apply]

private noncomputable def dotBilinCLM (m : ℕ) : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y₁ ↦ LinearMap.toContinuousLinearMap
        { toFun := fun y₂ ↦ y₁ ⬝ᵥ y₂
          map_add' := fun u₁ u₂ ↦ by simp [dotProduct_add]
          map_smul' := fun (r : ℝ) u₁ ↦ by simp [dotProduct_smul] }
      map_add' := fun y₁ y₂ ↦ by ext u₁; simp [add_dotProduct]
      map_smul' := fun (r : ℝ) y₁ ↦ by ext u₁; simp [smul_dotProduct] }

private lemma smul_invSymm_matrix_of_mulVec {n p m : ℕ}
    (μ : ℝ) (M : Matrix (Fin m) (Fin m) ℝ) (hM : M.IsSymm)
    (v : Fin m → ℝ) (T : Fin n → Fin p → (Fin m → ℝ)) (w : Fin p → ℝ) :
    μ⁻¹ • ((Matrix.of fun a b ↦ (M⁻¹ *ᵥ v) ⬝ᵥ T a b) *ᵥ w) =
    (Matrix.of fun a b ↦ μ⁻¹ * (v ⬝ᵥ (M⁻¹ *ᵥ T a b))) *ᵥ w := by
  have hmat : (Matrix.of fun a b ↦ μ⁻¹ * (v ⬝ᵥ (M⁻¹ *ᵥ T a b))) =
      μ⁻¹ • (Matrix.of fun a b ↦ (M⁻¹ *ᵥ v) ⬝ᵥ T a b) := by
    ext a b
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    rw [dotProduct_transpose_mulVec', hM.inv.eq]
  rw [hmat, smul_mulVec]

private lemma smul_invSymm_matrix_of_transpose_mulVec {n p m : ℕ}
    (μ : ℝ) (M : Matrix (Fin m) (Fin m) ℝ) (hM : M.IsSymm)
    (v : Fin m → ℝ) (T : Fin n → Fin p → (Fin m → ℝ)) (w : Fin n → ℝ) :
    μ⁻¹ • (((Matrix.of fun a b ↦ (M⁻¹ *ᵥ v) ⬝ᵥ T a b)ᵀ) *ᵥ w) =
    ((Matrix.of fun a b ↦ μ⁻¹ * (v ⬝ᵥ (M⁻¹ *ᵥ T a b)))ᵀ) *ᵥ w := by
  have hmat : (Matrix.of fun a b ↦ μ⁻¹ * (v ⬝ᵥ (M⁻¹ *ᵥ T a b))) =
      μ⁻¹ • (Matrix.of fun a b ↦ (M⁻¹ *ᵥ v) ⬝ᵥ T a b) := by
    ext a b
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    rw [dotProduct_transpose_mulVec', hM.inv.eq]
  rw [hmat, transpose_smul, smul_mulVec]

private lemma eventually_differentiableAt_of_contDiffAt {E F G : Type*}
    [TopologicalSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {φ : F → G} {x₀ : F} (hφ : ContDiffAt ℝ 2 φ x₀)
    {s : E → F} {z : E} (hs : ContinuousAt s z) (hsz : s z = x₀) :
    ∀ᶠ z' in 𝓝 z, DifferentiableAt ℝ φ (s z') := by
  obtain ⟨U, hU_nhds, hU_cd⟩ := hφ.contDiffOn (m := 1) (by norm_num) (by simp)
  rcases mem_nhds_iff.mp hU_nhds with ⟨V, hVU, hV_open, hxV⟩
  have hev : ∀ᶠ z' in 𝓝 z, s z' ∈ V := hs.eventually (by rw [hsz]; exact hV_open.mem_nhds hxV)
  filter_upwards [hev] with z' hz'
  exact ((hU_cd.mono hVU _ hz').contDiffAt (hV_open.mem_nhds hz')).differentiableAt one_ne_zero

private lemma hasFDerivAt_finset_sum {ι E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Finset ι} {f : ι → E → F} {f' : ι → E →L[ℝ] F} {z : E}
    (h : ∀ j ∈ s, HasFDerivAt (f j) (f' j) z) :
    HasFDerivAt (fun z' ↦ ∑ j ∈ s, f j z') (∑ j ∈ s, f' j) z := by
  have hsum : (∑ j ∈ s, f j) = fun z' ↦ ∑ j ∈ s, f j z' := by ext z'; simp [Finset.sum_apply]
  rw [← hsum]
  exact HasFDerivAt.sum h

/-- Second partial derivative `∂_x (∂_x F(x₀, u₀) e_b)` expressed via the uncurried second
derivative of `pq ↦ F pq.1 pq.2`. -/
private lemma fderiv_partialX_eq_uncurry {n q : ℕ} {M : Type*}
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {F : (Fin n → ℝ) → (Fin q → ℝ) → M} {x₀ : Fin n → ℝ} {u₀ : Fin q → ℝ}
    (hF : ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × (Fin q → ℝ) ↦ F p.1 p.2) (x₀, u₀))
    (b : Fin n) :
    fderiv ℝ (fun y ↦ fderiv ℝ (fun y' ↦ F y' u₀) y (Pi.single b 1)) x₀ =
    ((fderiv ℝ (fderiv ℝ (fun pq : (Fin n → ℝ) × (Fin q → ℝ) ↦ F pq.1 pq.2))
      (x₀, u₀)).flip (Pi.single b 1, 0)).comp
      (ContinuousLinearMap.inl ℝ (Fin n → ℝ) (Fin q → ℝ)) := by
  let G : (Fin n → ℝ) × (Fin q → ℝ) → M := fun pq ↦ F pq.1 pq.2
  have hG' : DifferentiableAt ℝ (fderiv ℝ G) (x₀, u₀) :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  obtain ⟨U, hU_nhds, hU_cd⟩ := hF.contDiffOn (m := 1) (by norm_num) (by simp)
  rcases mem_nhds_iff.mp hU_nhds with ⟨V, hVU, hV_open, hxV⟩
  have hinl : ∀ y : Fin n → ℝ, HasFDerivAt (fun y' : Fin n → ℝ ↦ (y', u₀))
      (ContinuousLinearMap.inl ℝ (Fin n → ℝ) (Fin q → ℝ)) y :=
    fun y ↦ (hasFDerivAt_id y).prodMk (hasFDerivAt_const u₀ y)
  have hev : (fun y ↦ fderiv ℝ (fun y' ↦ F y' u₀) y (Pi.single b 1)) =ᶠ[𝓝 x₀]
      fun y ↦ fderiv ℝ G (y, u₀) (Pi.single b 1, 0) := by
    have hcont : ContinuousAt (fun y : Fin n → ℝ ↦ (y, u₀)) x₀ :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [hcont.eventually (hV_open.mem_nhds hxV)] with y hy
    have hdiff : DifferentiableAt ℝ G (y, u₀) :=
      ((hU_cd.mono hVU _ hy).contDiffAt (hV_open.mem_nhds hy)).differentiableAt one_ne_zero
    change fderiv ℝ (G ∘ fun y' ↦ (y', u₀)) y (Pi.single b 1) = _
    rw [(hdiff.hasFDerivAt.comp y (hinl y)).fderiv]
    rfl
  have hchain : HasFDerivAt (fun y ↦ fderiv ℝ G (y, u₀) (Pi.single b 1, 0))
      (((fderiv ℝ (fderiv ℝ G) (x₀, u₀)).flip (Pi.single b 1, 0)).comp
        (ContinuousLinearMap.inl ℝ (Fin n → ℝ) (Fin q → ℝ))) x₀ := by
    have h1 : HasFDerivAt (fun pq ↦ fderiv ℝ G pq (Pi.single b 1, 0))
        ((fderiv ℝ (fderiv ℝ G) (x₀, u₀)).flip (Pi.single b 1, 0)) (x₀, u₀) := by
      simpa using hG'.hasFDerivAt.clm_apply
        (hasFDerivAt_const ((Pi.single b 1, 0) : (Fin n → ℝ) × (Fin q → ℝ)) (x₀, u₀))
    exact h1.comp x₀ (hinl x₀)
  exact (hchain.congr_of_eventuallyEq hev).fderiv

/-- Mixed partial derivative `∂_x (∂_u F(x₀, u₀) e_c)` expressed via the uncurried second
derivative of `pq ↦ F pq.1 pq.2`. -/
private lemma fderiv_partialU_eq_uncurry {n q : ℕ} {M : Type*}
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {F : (Fin n → ℝ) → (Fin q → ℝ) → M} {x₀ : Fin n → ℝ} {u₀ : Fin q → ℝ}
    (hF : ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × (Fin q → ℝ) ↦ F p.1 p.2) (x₀, u₀))
    (c : Fin q) :
    fderiv ℝ (fun y ↦ fderiv ℝ (fun v ↦ F y v) u₀ (Pi.single c 1)) x₀ =
    ((fderiv ℝ (fderiv ℝ (fun pq : (Fin n → ℝ) × (Fin q → ℝ) ↦ F pq.1 pq.2))
      (x₀, u₀)).flip (0, Pi.single c 1)).comp
      (ContinuousLinearMap.inl ℝ (Fin n → ℝ) (Fin q → ℝ)) := by
  let G : (Fin n → ℝ) × (Fin q → ℝ) → M := fun pq ↦ F pq.1 pq.2
  have hG' : DifferentiableAt ℝ (fderiv ℝ G) (x₀, u₀) :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  obtain ⟨U, hU_nhds, hU_cd⟩ := hF.contDiffOn (m := 1) (by norm_num) (by simp)
  rcases mem_nhds_iff.mp hU_nhds with ⟨V, hVU, hV_open, hxV⟩
  have hinl : HasFDerivAt (fun y' : Fin n → ℝ ↦ (y', u₀))
      (ContinuousLinearMap.inl ℝ (Fin n → ℝ) (Fin q → ℝ)) x₀ :=
    (hasFDerivAt_id x₀).prodMk (hasFDerivAt_const u₀ x₀)
  have hev : (fun y ↦ fderiv ℝ (fun v ↦ F y v) u₀ (Pi.single c 1)) =ᶠ[𝓝 x₀]
      fun y ↦ fderiv ℝ G (y, u₀) (0, Pi.single c 1) := by
    have hcont : ContinuousAt (fun y : Fin n → ℝ ↦ (y, u₀)) x₀ :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [hcont.eventually (hV_open.mem_nhds hxV)] with y hy
    have hdiff : DifferentiableAt ℝ G (y, u₀) :=
      ((hU_cd.mono hVU _ hy).contDiffAt (hV_open.mem_nhds hy)).differentiableAt one_ne_zero
    have hinr : HasFDerivAt (fun v : Fin q → ℝ ↦ (y, v))
        (ContinuousLinearMap.inr ℝ (Fin n → ℝ) (Fin q → ℝ)) u₀ :=
      (hasFDerivAt_const y u₀).prodMk (hasFDerivAt_id u₀)
    change fderiv ℝ (G ∘ fun v ↦ (y, v)) u₀ (Pi.single c 1) = _
    rw [(hdiff.hasFDerivAt.comp u₀ hinr).fderiv]
    rfl
  have hchain : HasFDerivAt (fun y ↦ fderiv ℝ G (y, u₀) (0, Pi.single c 1))
      (((fderiv ℝ (fderiv ℝ G) (x₀, u₀)).flip (0, Pi.single c 1)).comp
        (ContinuousLinearMap.inl ℝ (Fin n → ℝ) (Fin q → ℝ))) x₀ := by
    have h1 : HasFDerivAt (fun pq ↦ fderiv ℝ G pq (0, Pi.single c 1))
        ((fderiv ℝ (fderiv ℝ G) (x₀, u₀)).flip (0, Pi.single c 1)) (x₀, u₀) := by
      simpa using hG'.hasFDerivAt.clm_apply
        (hasFDerivAt_const ((0, Pi.single c 1) : (Fin n → ℝ) × (Fin q → ℝ)) (x₀, u₀))
    exact h1.comp x₀ hinl
  exact (hchain.congr_of_eventuallyEq hev).fderiv

/-- Differentiating `z ↦ vecGrad g z` at `x` for a `C^2` univariate scalar map `g` matches
multiplication by `selfHess g x`. -/
private lemma hasFDerivAt_vecGrad_univar {n : ℕ} {g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hg : ContDiffAt ℝ 2 g x) :
    HasFDerivAt (vecGrad g)
      (LinearMap.toContinuousLinearMap (selfHess g x).mulVecLin) x := by
  have hg' : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hsymm : IsSymmSndFDerivAt ℝ g x :=
    hg.isSymmSndFDerivAt (by simp)
  refine hasFDerivAt_pi'' fun i ↦ ?_
  have hcoord : (fun y ↦ vecGrad g y i) = fun y ↦ fderiv ℝ g y (Pi.single i 1) := rfl
  rw [hcoord]
  have hclm := hg'.hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single i (1 : ℝ)) x)
  refine hclm.congr_fderiv ?_
  ext dx
  simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap', mulVecLin_apply]
  have hdx := pi_eq_sum_single dx
  conv_lhs => rw [hdx]
  rw [selfHess_def]
  simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, of_apply]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [mul_comm (dx b)]
  congr 1
  have hb_deriv := (hg'.hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single b (1 : ℝ)) x)).fderiv
  simp only [ContinuousLinearMap.comp_zero, zero_add] at hb_deriv
  rw [hb_deriv]
  simp only [ContinuousLinearMap.flip_apply]
  exact hsymm (Pi.single b 1) (Pi.single i 1)

/-- Differentiating `y ↦ (vecJac H y)ᵀ *ᵥ c y` at `x` for `C^2` vector-valued `H`. -/
private lemma hasFDerivAt_vecJac_transpose_mulVec {n m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : (Fin n → ℝ) → (Fin m → ℝ)} {x : Fin n → ℝ}
    (hH : ContDiffAt ℝ 2 H x)
    {s : E → (Fin n → ℝ)} {s' : E →L[ℝ] (Fin n → ℝ)}
    {c : E → (Fin m → ℝ)} {c' : E →L[ℝ] (Fin m → ℝ)} {z : E}
    (hs : HasFDerivAt s s' z) (hsx : s z = x) (hc : HasFDerivAt c c' z) :
    HasFDerivAt (fun w ↦ (vecJac H (s w))ᵀ *ᵥ c w)
      ((LinearMap.toContinuousLinearMap
          (Matrix.of fun a b ↦
            c z ⬝ᵥ fderiv ℝ (fun y ↦ fderiv ℝ H y (Pi.single b 1)) x
              (Pi.single a 1)).mulVecLin).comp s' +
        (LinearMap.toContinuousLinearMap ((vecJac H x)ᵀ).mulVecLin).comp c') z := by
  have hH' : DifferentiableAt ℝ (fderiv ℝ H) x :=
    (hH.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hsymm : IsSymmSndFDerivAt ℝ H x :=
    hH.isSymmSndFDerivAt (by simp)
  refine hasFDerivAt_pi'' fun a ↦ ?_
  have hcoord : (fun w ↦ ((vecJac H (s w))ᵀ *ᵥ c w) a) =
      fun w ↦ c w ⬝ᵥ fderiv ℝ H (s w) (Pi.single a 1) := by
    ext w
    rw [vecJac_def, stdMatrix_def]
    simp [mulVec, dotProduct, transpose_apply, mul_comm]
  rw [hcoord]
  have hHa : HasFDerivAt (fun y ↦ fderiv ℝ H y (Pi.single a 1))
      ((fderiv ℝ (fderiv ℝ H) x).flip (Pi.single a 1)) (s z) := by
    rw [hsx]
    simpa using hH'.hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single a (1 : ℝ)) x)
  have hcomp := hHa.comp z hs
  have hbilin := (dotBilinCLM m).hasFDerivAt_of_bilinear hc hcomp
  refine hbilin.congr_fderiv ?_
  ext p
  simp only [dotBilinCLM, add_apply, ContinuousLinearMap.precompR_apply,
    ContinuousLinearMap.precompL_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply,
    LinearMap.coe_toContinuousLinearMap', mulVecLin_apply]
  change (c z ⬝ᵥ (fderiv ℝ (fderiv ℝ H) x (s' p)) (Pi.single a 1)) +
      (c' p ⬝ᵥ fderiv ℝ H (s z) (Pi.single a 1)) = _
  rw [hsx]
  have h2 : c' p ⬝ᵥ fderiv ℝ H x (Pi.single a 1) = ((vecJac H x)ᵀ *ᵥ c' p) a := by
    rw [vecJac_def, stdMatrix_def]
    simp [mulVec, dotProduct, transpose_apply, mul_comm]
  rw [h2]
  congr 1
  have hsp := pi_eq_sum_single (s' p)
  conv_lhs => rw [hsp]
  simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
    Pi.smul_apply, dotProduct_sum, dotProduct_smul, smul_eq_mul]
  simp only [mulVec, dotProduct, of_apply]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [mul_comm (s' p b)]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  have hb_deriv := (hH'.hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single b (1 : ℝ)) x)).fderiv
  simp only [ContinuousLinearMap.comp_zero, zero_add] at hb_deriv
  rw [hb_deriv]
  simp only [ContinuousLinearMap.flip_apply]
  exact congr_fun (hsymm (Pi.single b 1) (Pi.single a 1)) i

/-- Partial gradient derivative `p ↦ vecGrad (z ↦ g z (u p)) (x p)` wrt `(x, u)` for `C^2`
bivariate scalar `g`. -/
private lemma hasFDerivAt_partialGradX {n q : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : (Fin n → ℝ) → (Fin q → ℝ) → ℝ} {x₀ : Fin n → ℝ} {u₀ : Fin q → ℝ}
    (hg : ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × (Fin q → ℝ) ↦ g p.1 p.2) (x₀, u₀))
    {sx : E → (Fin n → ℝ)} {sx' : E →L[ℝ] (Fin n → ℝ)}
    {su : E → (Fin q → ℝ)} {su' : E →L[ℝ] (Fin q → ℝ)} {z : E}
    (hsx : HasFDerivAt sx sx' z) (hsx₀ : sx z = x₀)
    (hsu : HasFDerivAt su su' z) (hsu₀ : su z = u₀) :
    HasFDerivAt (fun w ↦ vecGrad (fun y ↦ g y (su w)) (sx w))
      ((LinearMap.toContinuousLinearMap (selfHess (fun y ↦ g y u₀) x₀).mulVecLin).comp sx' +
        (LinearMap.toContinuousLinearMap (crossHess g x₀ u₀).mulVecLin).comp su') z := by
  let G : (Fin n → ℝ) × (Fin q → ℝ) → ℝ := fun p ↦ g p.1 p.2
  have hG' : DifferentiableAt ℝ (fderiv ℝ G) (x₀, u₀) :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hsymm : IsSymmSndFDerivAt ℝ G (x₀, u₀) :=
    hg.isSymmSndFDerivAt (by simp)
  obtain ⟨U, hU_nhds, hU_cd⟩ := hg.contDiffOn (m := 1) (by norm_num) (by simp)
  rcases mem_nhds_iff.mp hU_nhds with ⟨V, hVU, hV_open, hxV⟩
  have hev_V : ∀ᶠ w in 𝓝 z, (sx w, su w) ∈ V :=
    (hsx.continuousAt.prodMk hsu.continuousAt).eventually
      (by dsimp; rw [hsx₀, hsu₀]; exact hV_open.mem_nhds hxV)
  refine hasFDerivAt_pi'' fun a ↦ ?_
  have hev_eq : (fun w ↦ vecGrad (fun y ↦ g y (su w)) (sx w) a) =ᶠ[𝓝 z]
      fun w ↦ fderiv ℝ G (sx w, su w) (Pi.single a 1, 0) := by
    filter_upwards [hev_V] with w hw
    have hdiff_G : DifferentiableAt ℝ G (sx w, su w) :=
      ((hU_cd.mono hVU _ hw).contDiffAt (hV_open.mem_nhds hw)).differentiableAt one_ne_zero
    have hinl : HasFDerivAt (fun y : Fin n → ℝ ↦ (y, su w))
        (ContinuousLinearMap.inl ℝ (Fin n → ℝ) (Fin q → ℝ)) (sx w) :=
      (hasFDerivAt_id (sx w)).prodMk (hasFDerivAt_const (su w) (sx w))
    change fderiv ℝ (G ∘ fun y ↦ (y, su w)) (sx w) (Pi.single a 1) = _
    rw [(hdiff_G.hasFDerivAt.comp (sx w) hinl).fderiv]
    rfl
  refine HasFDerivAt.congr_of_eventuallyEq ?_ hev_eq
  have hGa : HasFDerivAt (fun pq ↦ fderiv ℝ G pq (Pi.single a 1, 0))
      ((fderiv ℝ (fderiv ℝ G) (x₀, u₀)).flip (Pi.single a 1, 0)) (sx z, su z) := by
    rw [hsx₀, hsu₀]
    simpa using hG'.hasFDerivAt.clm_apply (hasFDerivAt_const ((Pi.single a 1, 0) :
      (Fin n → ℝ) × (Fin q → ℝ)) (x₀, u₀))
  refine (hGa.comp z (hsx.prodMk hsu)).congr_fderiv ?_
  ext p
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.proj_apply,
    LinearMap.coe_toContinuousLinearMap', mulVecLin_apply, Pi.add_apply]
  have hsplit_p : (sx' p, su' p) =
      (∑ b : Fin n, sx' p b • ((Pi.single b 1, 0) : (Fin n → ℝ) × (Fin q → ℝ))) +
      (∑ c : Fin q, su' p c • ((0, Pi.single c 1) : (Fin n → ℝ) × (Fin q → ℝ))) := by
    ext i
    · simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
    · simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hsplit_p]
  rw [selfHess_def, crossHess_def]
  simp only [map_add, map_sum, map_smul, add_apply, FunLike.coe_sum, FunLike.coe_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, of_apply]
  congr 1
  · refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [mul_comm (sx' p b), fderiv_partialX_eq_uncurry hg b]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.inl_apply]
    congr 1
    exact hsymm (Pi.single b 1, 0) (Pi.single a 1, 0)
  · refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [mul_comm (su' p c), fderiv_partialU_eq_uncurry hg c]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.inl_apply]
    congr 1
    exact hsymm (0, Pi.single c 1) (Pi.single a 1, 0)

/-- Schwarz symmetry for mixed second partial Fréchet derivatives. -/
private lemma second_mixed_fderiv_swap {n q : ℕ} {M : Type*}
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {F : (Fin n → ℝ) → (Fin q → ℝ) → M} {x₀ : Fin n → ℝ} {u₀ : Fin q → ℝ}
    (hF : ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × (Fin q → ℝ) ↦ F p.1 p.2) (x₀, u₀))
    (a : Fin n) (b : Fin q) :
    fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ F y v) x₀ (Pi.single a 1)) u₀ (Pi.single b 1) =
    fderiv ℝ (fun y ↦ fderiv ℝ (fun v ↦ F y v) u₀ (Pi.single b 1)) x₀ (Pi.single a 1) := by
  let G : (Fin n → ℝ) × (Fin q → ℝ) → M := fun pq ↦ F pq.1 pq.2
  have hG' : DifferentiableAt ℝ (fderiv ℝ G) (x₀, u₀) :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hsymm : IsSymmSndFDerivAt ℝ G (x₀, u₀) :=
    hF.isSymmSndFDerivAt (by simp)
  obtain ⟨U, hU_nhds, hU_cd⟩ := hF.contDiffOn (m := 1) (by norm_num) (by simp)
  rcases mem_nhds_iff.mp hU_nhds with ⟨V, hVU, hV_open, hxV⟩
  have hinr_u : HasFDerivAt (fun v' : Fin q → ℝ ↦ (x₀, v'))
      (ContinuousLinearMap.inr ℝ (Fin n → ℝ) (Fin q → ℝ)) u₀ :=
    (hasFDerivAt_const x₀ u₀).prodMk (hasFDerivAt_id u₀)
  have hev_lhs : (fun v ↦ fderiv ℝ (fun y ↦ F y v) x₀ (Pi.single a 1)) =ᶠ[𝓝 u₀]
      fun v ↦ fderiv ℝ G (x₀, v) (Pi.single a 1, 0) := by
    have hcont_inr : ContinuousAt (fun v : Fin q → ℝ ↦ (x₀, v)) u₀ :=
      continuousAt_const.prodMk continuousAt_id
    filter_upwards [hcont_inr.eventually (hV_open.mem_nhds hxV)] with v hv
    have hdiff_v : DifferentiableAt ℝ G (x₀, v) :=
      ((hU_cd.mono hVU _ hv).contDiffAt (hV_open.mem_nhds hv)).differentiableAt one_ne_zero
    have hinl_v : HasFDerivAt (fun y : Fin n → ℝ ↦ (y, v))
        (ContinuousLinearMap.inl ℝ (Fin n → ℝ) (Fin q → ℝ)) x₀ :=
      (hasFDerivAt_id x₀).prodMk (hasFDerivAt_const v x₀)
    change fderiv ℝ (G ∘ fun y ↦ (y, v)) x₀ (Pi.single a 1) = _
    rw [(hdiff_v.hasFDerivAt.comp x₀ hinl_v).fderiv]
    rfl
  have hlhs_chain : HasFDerivAt (fun v ↦ fderiv ℝ G (x₀, v) (Pi.single a 1, 0))
      (((fderiv ℝ (fderiv ℝ G) (x₀, u₀)).flip (Pi.single a 1, 0)).comp
        (ContinuousLinearMap.inr ℝ (Fin n → ℝ) (Fin q → ℝ))) u₀ := by
    have h1 : HasFDerivAt (fun pq ↦ fderiv ℝ G pq (Pi.single a 1, 0))
        ((fderiv ℝ (fderiv ℝ G) (x₀, u₀)).flip (Pi.single a 1, 0)) (x₀, u₀) := by
      simpa using hG'.hasFDerivAt.clm_apply
        (hasFDerivAt_const ((Pi.single a 1, 0) : (Fin n → ℝ) × (Fin q → ℝ)) (x₀, u₀))
    exact h1.comp u₀ hinr_u
  rw [(hlhs_chain.congr_of_eventuallyEq hev_lhs).fderiv, fderiv_partialU_eq_uncurry hF b]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.inr_apply, ContinuousLinearMap.inl_apply]
  exact hsymm (0, Pi.single b 1) (Pi.single a 1, 0)

/-- Schwarz symmetry for `crossHess`: `crossHess (fun v y ↦ g y v) u₀ x₀ = (crossHess g x₀ u₀)ᵀ`. -/
private lemma crossHess_swap {n q : ℕ}
    {g : (Fin n → ℝ) → (Fin q → ℝ) → ℝ} {x₀ : Fin n → ℝ} {u₀ : Fin q → ℝ}
    (hg : ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × (Fin q → ℝ) ↦ g p.1 p.2) (x₀, u₀)) :
    crossHess (fun v y ↦ g y v) u₀ x₀ = (crossHess g x₀ u₀)ᵀ := by
  ext b a
  exact second_mixed_fderiv_swap hg a b

/-- Schwarz symmetry for `vecTensor2`: swapping arguments transposes `(a, b)`. -/
private lemma vecTensor2_swap {n q m : ℕ}
    {F : (Fin n → ℝ) → (Fin q → ℝ) → (Fin m → ℝ)} {x₀ : Fin n → ℝ} {u₀ : Fin q → ℝ}
    (hF : ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × (Fin q → ℝ) ↦ F p.1 p.2) (x₀, u₀))
    (a : Fin n) (b : Fin q) :
    vecTensor2 (fun v y ↦ F y v) u₀ x₀ b a = vecTensor2 F x₀ u₀ a b :=
  second_mixed_fderiv_swap hF a b

/-- Partial gradient derivative `p ↦ vecGrad (v ↦ g (x p) v) (u p)` wrt `(x, u)` for `C^2`
bivariate scalar `g`, matching `(crossHess g x₀ u₀)ᵀ *ᵥ sx' p + selfHess (g x₀ ·) u₀ *ᵥ su' p`. -/
private lemma hasFDerivAt_partialGradU {n q : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : (Fin n → ℝ) → (Fin q → ℝ) → ℝ} {x₀ : Fin n → ℝ} {u₀ : Fin q → ℝ}
    (hg : ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × (Fin q → ℝ) ↦ g p.1 p.2) (x₀, u₀))
    {sx : E → (Fin n → ℝ)} {sx' : E →L[ℝ] (Fin n → ℝ)}
    {su : E → (Fin q → ℝ)} {su' : E →L[ℝ] (Fin q → ℝ)} {z : E}
    (hsx : HasFDerivAt sx sx' z) (hsx₀ : sx z = x₀)
    (hsu : HasFDerivAt su su' z) (hsu₀ : su z = u₀) :
    HasFDerivAt (fun w ↦ vecGrad (fun v ↦ g (sx w) v) (su w))
      ((LinearMap.toContinuousLinearMap ((crossHess g x₀ u₀)ᵀ).mulVecLin).comp sx' +
        (LinearMap.toContinuousLinearMap (selfHess (fun v ↦ g x₀ v) u₀).mulVecLin).comp su') z := by
  have hswap : ContDiffAt ℝ 2 (fun p : (Fin q → ℝ) × (Fin n → ℝ) ↦ p.swap) (u₀, x₀) :=
    (contDiff_snd.prodMk contDiff_fst).contDiffAt
  have hg_swap : ContDiffAt ℝ 2 (fun p : (Fin q → ℝ) × (Fin n → ℝ) ↦ g p.2 p.1) (u₀, x₀) := by
    simpa [Function.comp_def] using hg.comp (u₀, x₀) hswap
  have hbase := hasFDerivAt_partialGradX (g := fun v y ↦ g y v) hg_swap hsu hsu₀ hsx hsx₀
  rw [crossHess_swap hg] at hbase
  refine hbase.congr_fderiv ?_
  ext p a
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap', mulVecLin_apply, Pi.add_apply]
  ring

/-- Differentiating `w ↦ (vecJac (y ↦ F y (su w)) (sx w))ᵀ *ᵥ c w` for `C^2` bivariate `F`. -/
private lemma hasFDerivAt_partialJacX_transpose_mulVec {n q m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : (Fin n → ℝ) → (Fin q → ℝ) → (Fin m → ℝ)} {x₀ : Fin n → ℝ} {u₀ : Fin q → ℝ}
    (hF : ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × (Fin q → ℝ) ↦ F p.1 p.2) (x₀, u₀))
    {sx : E → (Fin n → ℝ)} {sx' : E →L[ℝ] (Fin n → ℝ)}
    {su : E → (Fin q → ℝ)} {su' : E →L[ℝ] (Fin q → ℝ)}
    {c : E → (Fin m → ℝ)} {c' : E →L[ℝ] (Fin m → ℝ)} {z : E}
    (hsx : HasFDerivAt sx sx' z) (hsx₀ : sx z = x₀)
    (hsu : HasFDerivAt su su' z) (hsu₀ : su z = u₀)
    (hc : HasFDerivAt c c' z) :
    HasFDerivAt (fun w ↦ (vecJac (fun y ↦ F y (su w)) (sx w))ᵀ *ᵥ c w)
      ((LinearMap.toContinuousLinearMap
          (Matrix.of fun a b ↦
            c z ⬝ᵥ fderiv ℝ (fun y₁ ↦ fderiv ℝ (fun y₂ ↦ F y₂ u₀) y₁ (Pi.single b 1)) x₀
              (Pi.single a 1)).mulVecLin).comp sx' +
        (LinearMap.toContinuousLinearMap
          (Matrix.of fun a b ↦
            c z ⬝ᵥ vecTensor2 F x₀ u₀ a b).mulVecLin).comp su' +
        (LinearMap.toContinuousLinearMap ((vecJac (fun y ↦ F y u₀) x₀)ᵀ).mulVecLin).comp c') z := by
  let G : (Fin n → ℝ) × (Fin q → ℝ) → (Fin m → ℝ) := fun p ↦ F p.1 p.2
  have hG' : DifferentiableAt ℝ (fderiv ℝ G) (x₀, u₀) :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hsymm : IsSymmSndFDerivAt ℝ G (x₀, u₀) :=
    hF.isSymmSndFDerivAt (by simp)
  obtain ⟨U, hU_nhds, hU_cd⟩ := hF.contDiffOn (m := 1) (by norm_num) (by simp)
  rcases mem_nhds_iff.mp hU_nhds with ⟨V, hVU, hV_open, hxV⟩
  have hev_V : ∀ᶠ w in 𝓝 z, (sx w, su w) ∈ V :=
    (hsx.continuousAt.prodMk hsu.continuousAt).eventually
      (by dsimp; rw [hsx₀, hsu₀]; exact hV_open.mem_nhds hxV)
  refine hasFDerivAt_pi'' fun a ↦ ?_
  have hev_eq : (fun w ↦ ((vecJac (fun y ↦ F y (su w)) (sx w))ᵀ *ᵥ c w) a) =ᶠ[𝓝 z]
      fun w ↦ c w ⬝ᵥ fderiv ℝ G (sx w, su w) (Pi.single a 1, 0) := by
    filter_upwards [hev_V] with w hw
    have hdiff_G : DifferentiableAt ℝ G (sx w, su w) :=
      ((hU_cd.mono hVU _ hw).contDiffAt (hV_open.mem_nhds hw)).differentiableAt one_ne_zero
    have hinl : HasFDerivAt (fun y : Fin n → ℝ ↦ (y, su w))
        (ContinuousLinearMap.inl ℝ (Fin n → ℝ) (Fin q → ℝ)) (sx w) :=
      (hasFDerivAt_id (sx w)).prodMk (hasFDerivAt_const (su w) (sx w))
    have hcoord : ((vecJac (fun y ↦ F y (su w)) (sx w))ᵀ *ᵥ c w) a =
        c w ⬝ᵥ fderiv ℝ (G ∘ fun y ↦ (y, su w)) (sx w) (Pi.single a 1) := by
      rw [vecJac_def, stdMatrix_def]
      simp [G, Function.comp_def, mulVec, dotProduct, transpose_apply, mul_comm]
    rw [hcoord, (hdiff_G.hasFDerivAt.comp (sx w) hinl).fderiv]
    rfl
  refine HasFDerivAt.congr_of_eventuallyEq ?_ hev_eq
  have hGa : HasFDerivAt (fun pq ↦ fderiv ℝ G pq (Pi.single a 1, 0))
      ((fderiv ℝ (fderiv ℝ G) (x₀, u₀)).flip (Pi.single a 1, 0)) (sx z, su z) := by
    rw [hsx₀, hsu₀]
    simpa using hG'.hasFDerivAt.clm_apply (hasFDerivAt_const ((Pi.single a 1, 0) :
      (Fin n → ℝ) × (Fin q → ℝ)) (x₀, u₀))
  refine ((dotBilinCLM m).hasFDerivAt_of_bilinear hc (hGa.comp z (hsx.prodMk hsu))).congr_fderiv ?_
  ext p
  simp only [dotBilinCLM, add_apply, ContinuousLinearMap.precompR_apply,
    ContinuousLinearMap.precompL_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply,
    LinearMap.coe_toContinuousLinearMap', mulVecLin_apply, Pi.add_apply]
  change (c z ⬝ᵥ (fderiv ℝ (fderiv ℝ G) (x₀, u₀) (sx' p, su' p)) (Pi.single a 1, 0)) +
      (c' p ⬝ᵥ fderiv ℝ G (sx z, su z) (Pi.single a 1, 0)) = _
  rw [hsx₀, hsu₀]
  have h2 : c' p ⬝ᵥ fderiv ℝ G (x₀, u₀) (Pi.single a 1, 0) =
      ((vecJac (fun y ↦ F y u₀) x₀)ᵀ *ᵥ c' p) a := by
    have hinl0 : HasFDerivAt (fun y : Fin n → ℝ ↦ (y, u₀))
        (ContinuousLinearMap.inl ℝ (Fin n → ℝ) (Fin q → ℝ)) x₀ :=
      (hasFDerivAt_id x₀).prodMk (hasFDerivAt_const u₀ x₀)
    have hval : fderiv ℝ G (x₀, u₀) (Pi.single a 1, 0) =
        fderiv ℝ (G ∘ fun y ↦ (y, u₀)) x₀ (Pi.single a 1) := by
      rw [((hF.differentiableAt two_ne_zero).hasFDerivAt.comp x₀ hinl0).fderiv]; rfl
    rw [hval, vecJac_def, stdMatrix_def]
    simp [G, Function.comp_def, mulVec, dotProduct, transpose_apply, mul_comm]
  rw [h2]
  congr 1
  have hsplit_p : (sx' p, su' p) =
      (∑ b : Fin n, sx' p b • ((Pi.single b 1, 0) : (Fin n → ℝ) × (Fin q → ℝ))) +
      (∑ c_idx : Fin q, su' p c_idx • ((0, Pi.single c_idx 1) : (Fin n → ℝ) × (Fin q → ℝ))) := by
    ext i
    · simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
    · simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hsplit_p]
  simp only [vecTensor2_def, map_add, map_sum, map_smul, add_apply, FunLike.coe_sum,
    FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, dotProduct_add, dotProduct_sum,
    dotProduct_smul, smul_eq_mul, mulVec, of_apply]
  rw [dotProduct, dotProduct]
  congr 1
  · refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [mul_comm (sx' p b), fderiv_partialX_eq_uncurry hF b]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.inl_apply, hsymm (Pi.single b 1, 0) (Pi.single a 1, 0)]
    rfl
  · refine Finset.sum_congr rfl fun c_idx _ ↦ ?_
    rw [mul_comm (su' p c_idx), fderiv_partialU_eq_uncurry hF c_idx]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.inl_apply, hsymm (0, Pi.single c_idx 1) (Pi.single a 1, 0)]
    rfl

/-- Differentiating `w ↦ (vecJac (v ↦ F (sx w) v) (su w))ᵀ *ᵥ c w` for `C^2` bivariate `F`. -/
private lemma hasFDerivAt_partialJacU_transpose_mulVec {n q m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : (Fin n → ℝ) → (Fin q → ℝ) → (Fin m → ℝ)} {x₀ : Fin n → ℝ} {u₀ : Fin q → ℝ}
    (hF : ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × (Fin q → ℝ) ↦ F p.1 p.2) (x₀, u₀))
    {sx : E → (Fin n → ℝ)} {sx' : E →L[ℝ] (Fin n → ℝ)}
    {su : E → (Fin q → ℝ)} {su' : E →L[ℝ] (Fin q → ℝ)}
    {c : E → (Fin m → ℝ)} {c' : E →L[ℝ] (Fin m → ℝ)} {z : E}
    (hsx : HasFDerivAt sx sx' z) (hsx₀ : sx z = x₀)
    (hsu : HasFDerivAt su su' z) (hsu₀ : su z = u₀)
    (hc : HasFDerivAt c c' z) :
    HasFDerivAt (fun w ↦ (vecJac (fun v ↦ F (sx w) v) (su w))ᵀ *ᵥ c w)
      ((LinearMap.toContinuousLinearMap
          ((Matrix.of fun a b ↦
            c z ⬝ᵥ vecTensor2 F x₀ u₀ a b)ᵀ).mulVecLin).comp sx' +
        (LinearMap.toContinuousLinearMap
          (Matrix.of fun a b ↦
            c z ⬝ᵥ fderiv ℝ (fun v₁ ↦ fderiv ℝ (fun v₂ ↦ F x₀ v₂) v₁ (Pi.single b 1)) u₀
              (Pi.single a 1)).mulVecLin).comp su' +
        (LinearMap.toContinuousLinearMap ((vecJac (fun v ↦ F x₀ v) u₀)ᵀ).mulVecLin).comp c') z := by
  have hswap : ContDiffAt ℝ 2 (fun p : (Fin q → ℝ) × (Fin n → ℝ) ↦ p.swap) (u₀, x₀) :=
    (contDiff_snd.prodMk contDiff_fst).contDiffAt
  have hF_swap : ContDiffAt ℝ 2 (fun p : (Fin q → ℝ) × (Fin n → ℝ) ↦ F p.2 p.1) (u₀, x₀) := by
    simpa [Function.comp_def] using hF.comp (u₀, x₀) hswap
  have hbase := hasFDerivAt_partialJacX_transpose_mulVec (F := fun v y ↦ F y v) hF_swap
    hsu hsu₀ hsx hsx₀ hc
  refine hbase.congr_fderiv ?_
  ext p a
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap', mulVecLin_apply, Pi.add_apply]
  congr 1
  rw [add_comm]
  congr 1
  simp only [mulVec, dotProduct, transpose_apply, of_apply]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [vecTensor2_swap hF b a]

end CoordinateSecondOrderHelpers

section HessianBridges

variable {T t nx ny nu : ℕ}

/-- Linear functional builder sending `g : Fin m → ℝ` and `L : TrajectoryVec T t nx nu →L[ℝ]
(Fin m → ℝ)` to the continuous linear form `w ↦ g ⬝ᵥ L w`. -/
private noncomputable def dotFormCLM {m : ℕ}
    (L : TrajectoryVec T t nx nu →L[ℝ] (Fin m → ℝ)) :
    (Fin m → ℝ) →L[ℝ] (TrajectoryVec T t nx nu →L[ℝ] ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun g ↦
        LinearMap.toContinuousLinearMap
          { toFun := fun w ↦ g ⬝ᵥ L w
            map_add' := fun w₁ w₂ ↦ by simp [map_add, dotProduct_add]
            map_smul' := fun (c : ℝ) w ↦ by simp [map_smul, dotProduct_smul] }
      map_add' := fun g₁ g₂ ↦ by ext w; simp [add_dotProduct]
      map_smul' := fun (c : ℝ) g ↦ by ext w; simp [smul_dotProduct] }

@[simp]
private lemma dotFormCLM_apply {m : ℕ} (L : TrajectoryVec T t nx nu →L[ℝ] (Fin m → ℝ))
    (g : Fin m → ℝ) (w : TrajectoryVec T t nx nu) :
    dotFormCLM L g w = g ⬝ᵥ L w := rfl

private lemma hasFDerivAt_dotFormCLM {m : ℕ}
    (L : TrajectoryVec T t nx nu →L[ℝ] (Fin m → ℝ))
    {g : TrajectoryVec T t nx nu → (Fin m → ℝ)}
    {g' : TrajectoryVec T t nx nu →L[ℝ] (Fin m → ℝ)}
    {z : TrajectoryVec T t nx nu} (hg : HasFDerivAt g g' z) :
    HasFDerivAt (fun z' ↦ dotFormCLM L (g z')) ((dotFormCLM L).comp g') z :=
  (dotFormCLM L).hasFDerivAt.comp z hg

/-- Continuous linear projection onto the `k`-th state block (`0` for `k ≥ T + 1`). -/
private noncomputable def stateBlockCLM (T t nx nu k : ℕ) :
    TrajectoryVec T t nx nu →L[ℝ] (Fin nx → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ if hk : k < T + 1 then unpackState v ⟨k, hk⟩ else 0
      map_add' := fun a b ↦ by split_ifs <;> [ext i; simp]; rfl
      map_smul' := fun (c : ℝ) a ↦ by split_ifs <;> [ext i; simp]; rfl }

/-- Continuous linear projection onto the `j`-th future control increment (`0` for `j < t`
or `j ≥ T`). -/
private noncomputable def ctrlBlockCLM (T t nx nu j : ℕ) :
    TrajectoryVec T t nx nu →L[ℝ] (Fin nu → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦
        if hjt : j < t then 0
        else if hjT : j < T then unpackControl v ⟨j - t, by omega⟩
        else 0
      map_add' := fun a b ↦ by split_ifs <;> [simp; ext i; simp]; rfl
      map_smul' := fun (c : ℝ) a ↦ by split_ifs <;> [simp; ext i; simp]; rfl }

/-- Affine control splicing `u_j(z')` equal to `uPast j` for `j < t` and `unpackControl z'`
for `t ≤ j < T`. -/
private noncomputable def ctrlAffineMap (T t nx nu : ℕ) (uPast : ℕ → (Fin nu → ℝ))
    (j : ℕ) (z' : TrajectoryVec T t nx nu) : Fin nu → ℝ :=
  if j < t then uPast j else ctrlBlockCLM T t nx nu j z'

private lemma hasFDerivAt_ctrlAffineMap (T t nx nu : ℕ) (uPast : ℕ → (Fin nu → ℝ))
    (j : ℕ) (z : TrajectoryVec T t nx nu) :
    HasFDerivAt (ctrlAffineMap T t nx nu uPast j) (ctrlBlockCLM T t nx nu j) z := by
  by_cases hjt : j < t
  · have hconst : ctrlAffineMap T t nx nu uPast j = fun _ ↦ uPast j := by
      ext1 v; simp [ctrlAffineMap, hjt]
    have h0 : ctrlBlockCLM T t nx nu j = 0 := by
      ext v i; simp [ctrlBlockCLM, hjt]
    rw [hconst, h0]
    exact hasFDerivAt_const (uPast j) z
  · have hlin : ctrlAffineMap T t nx nu uPast j = ctrlBlockCLM T t nx nu j := by
      ext1 v; simp [ctrlAffineMap, hjt]
    rw [hlin]
    exact (ctrlBlockCLM T t nx nu j).hasFDerivAt

private lemma sum_fin_ctrl_eq_sum_range (ht : t ≤ T) (g : ℕ → Fin nu → ℝ)
    (w : TrajectoryVec T t nx nu) :
    (∑ m : Fin (T - t), g (t + m.val) ⬝ᵥ unpackControl w m) =
    ∑ j ∈ Finset.range T, g j ⬝ᵥ ctrlBlockCLM T t nx nu j w := by
  have hlu_val : ∀ j (hj : j < T),
      ctrlBlockCLM T t nx nu j w = if hjt : t ≤ j then unpackControl w ⟨j - t, by omega⟩ else 0 :=
    fun j hj ↦ by
      by_cases hjt : j < t
      · simp [ctrlBlockCLM, hjt, Nat.not_le.mpr hjt]
      · simp [ctrlBlockCLM, hjt, hj, Nat.le_of_not_lt hjt]
  have hsplit : ∑ j ∈ Finset.range T, g j ⬝ᵥ ctrlBlockCLM T t nx nu j w =
      ∑ j ∈ Finset.Ico t T, g j ⬝ᵥ
        if hjm : j - t < T - t then unpackControl w ⟨j - t, hjm⟩ else 0 := by
    have hdecomp : Finset.range T = Finset.range t ∪ Finset.Ico t T := by
      ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range t) (Finset.Ico t T) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2; omega
    rw [hdecomp, Finset.sum_union hdisj]
    have h0 : ∑ j ∈ Finset.range t, g j ⬝ᵥ ctrlBlockCLM T t nx nu j w = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjt := Finset.mem_range.mp hj
      have hlu0 : ctrlBlockCLM T t nx nu j w = 0 := by simp [ctrlBlockCLM, hjt]
      rw [hlu0, dotProduct_zero]
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjIco := Finset.mem_Ico.mp hj
    have hjm : j - t < T - t := by omega
    rw [hlu_val j hjIco.2, dite_eq_left hjIco.1, dite_eq_left hjm]
  rw [hsplit]
  have hIco : ∑ j ∈ Finset.Ico t T,
      g j ⬝ᵥ (if hjm : j - t < T - t then unpackControl w ⟨j - t, hjm⟩ else 0) =
      ∑ m ∈ Finset.range (T - t),
        g (t + m) ⬝ᵥ (if hm : m < T - t then unpackControl w ⟨m, hm⟩ else 0) := by
    refine Finset.sum_nbij' (fun j ↦ j - t) (fun m ↦ t + m) ?_ ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢; omega
    · intro m hm; simp only [Finset.mem_range, Finset.mem_Ico] at hm ⊢; omega
    · intro j hj; simp only [Finset.mem_Ico] at hj; omega
    · intro m _; omega
    · intro j hj
      simp only [Finset.mem_Ico] at hj
      have hadd : t + (j - t) = j := by omega
      simp [hadd]
  rw [hIco, ← Fin.sum_univ_eq_sum_range (fun m ↦
    g (t + m) ⬝ᵥ (if hm : m < T - t then unpackControl w ⟨m, hm⟩ else 0))]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [dite_eq_left m.isLt]

private lemma sum_range_succ_ite_eq {α : Type*} [AddCommMonoid α]
    (T : ℕ) (a : α) (b : ℕ → α) :
    (∑ k ∈ Finset.range (T + 1), if k = T then a else b k) =
    (∑ k ∈ Finset.range T, b k) + a := by
  rw [Finset.sum_range_succ, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_range.mp hk).ne

private lemma sum_range_succ'_ite_zero {α : Type*} [AddCommMonoid α]
    (T : ℕ) (a : α) (b : ℕ → α) :
    (∑ k ∈ Finset.range (T + 1), if k = 0 then a else b k) =
    a + ∑ k ∈ Finset.range T, b (k + 1) := by
  rw [Finset.sum_range_succ', ite_eq_left_iff.mpr fun h ↦ absurd rfl h, add_comm]
  congr 1

private lemma sum_range_succ_ite_Icc {α : Type*} [AddCommMonoid α]
    (ht : t ≤ T) (b : ℕ → α) :
    (∑ k ∈ Finset.range (T + 1), if 1 ≤ k ∧ k ≤ t then b k else 0) =
    ∑ k ∈ Finset.Icc 1 t, b k := by
  rw [← Finset.sum_filter]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  omega

/-- Rewrites the block-gradient linear functional from `hasFDerivAt_trajObjective_eq_blockGrad`
into the expanded sum of `dotFormCLM` terms. -/
private lemma blockGradCLM_eq_expanded
    (ht : t ≤ T) (μ : ℝ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (ℓT : (Fin nx → ℝ) → ℝ)
    (xHat0 : Fin nx → ℝ) (yMeas : ℕ → (Fin ny → ℝ))
    (P : Matrix (Fin nx) (Fin nx) ℝ)
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ)
    (x : ℕ → (Fin nx → ℝ)) (u : ℕ → (Fin nu → ℝ)) :
    LinearMap.toContinuousLinearMap
      (LinearMap.mk
        (AddHom.mk
          (fun v : TrajectoryVec T t nx nu ↦
            (∑ k : Fin (T + 1),
              blockGradX T t μ f h ℓ ℓT xHat0 yMeas P Q R x u k.val ⬝ᵥ unpackState v k) +
            (∑ m : Fin (T - t),
              blockGradU μ f ℓ Q x u (t + m.val) ⬝ᵥ unpackControl v m))
          fun v₁ v₂ ↦ by
            simp only [show ∀ k, unpackState (v₁ + v₂) k = unpackState v₁ k + unpackState v₂ k
                from fun _ ↦ rfl,
              show ∀ m, unpackControl (v₁ + v₂) m = unpackControl v₁ m + unpackControl v₂ m
                from fun _ ↦ rfl,
              dotProduct_add, Finset.sum_add_distrib]
            ring)
        fun (c : ℝ) (v : TrajectoryVec T t nx nu) ↦ by
          simp only [RingHom.id_apply,
            show ∀ k, unpackState (c • v) k = c • unpackState v k from fun _ ↦ rfl,
            show ∀ m, unpackControl (c • v) m = c • unpackControl v m from fun _ ↦ rfl,
            dotProduct_smul, smul_eq_mul, ← Finset.mul_sum]
          ring) =
    (∑ j ∈ Finset.range T,
      (dotFormCLM (stateBlockCLM T t nx nu j) (costGradX ℓ x u j) +
       dotFormCLM (ctrlBlockCLM T t nx nu j) (costGradU ℓ x u j))) +
    dotFormCLM (stateBlockCLM T t nx nu T) (termGradX ℓT (x T)) -
    dotFormCLM (stateBlockCLM T t nx nu 0) (μ⁻¹ • (P⁻¹ *ᵥ (x 0 - xHat0))) +
    (∑ j ∈ Finset.Icc 1 t,
      dotFormCLM (stateBlockCLM T t nx nu j)
        (μ⁻¹ • ((measJacX h x j)ᵀ *ᵥ ((R j)⁻¹ *ᵥ measDefect h yMeas x j)))) -
    (∑ j ∈ Finset.range T,
      dotFormCLM (stateBlockCLM T t nx nu (j + 1))
        (μ⁻¹ • ((Q (j + 1))⁻¹ *ᵥ stateDefect f x u j))) +
    (∑ j ∈ Finset.range T,
      dotFormCLM (stateBlockCLM T t nx nu j)
        (μ⁻¹ • ((dynJacX f x u j)ᵀ *ᵥ ((Q (j + 1))⁻¹ *ᵥ stateDefect f x u j)))) +
    (∑ j ∈ Finset.range T,
      dotFormCLM (ctrlBlockCLM T t nx nu j)
        (μ⁻¹ • ((dynJacU f x u j)ᵀ *ᵥ ((Q (j + 1))⁻¹ *ᵥ stateDefect f x u j)))) := by
  ext v
  simp only [add_apply, sub_apply, sum_apply, dotFormCLM_apply,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
  have hlhs_x : ∑ k : Fin (T + 1),
      blockGradX T t μ f h ℓ ℓT xHat0 yMeas P Q R x u k.val ⬝ᵥ unpackState v k =
      ∑ k ∈ Finset.range (T + 1),
        blockGradX T t μ f h ℓ ℓT xHat0 yMeas P Q R x u k ⬝ᵥ stateBlockCLM T t nx nu k v := by
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦
      blockGradX T t μ f h ℓ ℓT xHat0 yMeas P Q R x u k ⬝ᵥ stateBlockCLM T t nx nu k v)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [stateBlockCLM, k.isLt]
  rw [hlhs_x, sum_fin_ctrl_eq_sum_range ht (blockGradU μ f ℓ Q x u) v]
  have hblock_exp : ∀ k ∈ Finset.range (T + 1),
      blockGradX T t μ f h ℓ ℓT xHat0 yMeas P Q R x u k ⬝ᵥ stateBlockCLM T t nx nu k v =
      (if k = T then termGradX ℓT (x T) ⬝ᵥ stateBlockCLM T t nx nu T v
        else costGradX ℓ x u k ⬝ᵥ stateBlockCLM T t nx nu k v +
          (μ⁻¹ • ((dynJacX f x u k)ᵀ *ᵥ ((Q (k + 1))⁻¹ *ᵥ stateDefect f x u k))) ⬝ᵥ
            stateBlockCLM T t nx nu k v) -
      (if k = 0 then (μ⁻¹ • (P⁻¹ *ᵥ (x 0 - xHat0))) ⬝ᵥ stateBlockCLM T t nx nu 0 v
        else (μ⁻¹ • ((Q k)⁻¹ *ᵥ stateDefect f x u (k - 1))) ⬝ᵥ stateBlockCLM T t nx nu k v) +
      (if 1 ≤ k ∧ k ≤ t then
        (μ⁻¹ • ((measJacX h x k)ᵀ *ᵥ ((R k)⁻¹ *ᵥ measDefect h yMeas x k))) ⬝ᵥ
          stateBlockCLM T t nx nu k v
        else 0) := by
    intro k _
    rw [blockGradX_def]
    split_ifs with hk0
    · subst hk0
      have hsb : stateBlockCLM T t nx nu 0 v = stateBlockCLM T t nx nu T v :=
        congrArg (fun m ↦ stateBlockCLM T t nx nu m v) ‹0 = T›
      simp only [hsb, add_dotProduct, sub_dotProduct]
    · subst hk0; simp [add_dotProduct, sub_dotProduct]
    · subst hk0
      have hsb : stateBlockCLM T t nx nu 0 v = stateBlockCLM T t nx nu T v :=
        congrArg (fun m ↦ stateBlockCLM T t nx nu m v) ‹0 = T›
      simp only [hsb, add_dotProduct, sub_dotProduct, smul_zero, zero_dotProduct]
    · subst hk0; simp [add_dotProduct, sub_dotProduct]
    · have hsucc : k - 1 + 1 = k := Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)
      rw [stateDefect_def, hsucc, ‹k = T›]
      simp only [add_dotProduct, sub_dotProduct]
    · have hsucc : k - 1 + 1 = k := Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)
      simp only [stateDefect_def, add_dotProduct, sub_dotProduct, hsucc]
    · have hsucc : k - 1 + 1 = k := Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)
      rw [stateDefect_def, hsucc, ‹k = T›]
      simp only [sub_dotProduct, smul_zero, add_zero]
    · have hsucc : k - 1 + 1 = k := Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)
      simp only [stateDefect_def, add_dotProduct, sub_dotProduct, smul_zero, add_zero, hsucc]
  rw [Finset.sum_congr rfl hblock_exp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    sum_range_succ_ite_eq, sum_range_succ'_ite_zero, sum_range_succ_ite_Icc ht,
    Finset.sum_add_distrib]
  simp only [blockGradU_def, add_dotProduct, Finset.sum_add_distrib, Nat.add_sub_cancel]
  ring

/-- Second-order Fréchet derivative of `trajObjective` at `z` in directions `(p, w)` equals the
block dot-product of `(blockHessActionX, blockHessActionU)` under `C^2` regularity. -/
theorem hessian_trajObjective_eq_blockHessAction
    (ht : t ≤ T) (μ : ℝ) (hμ : μ ≠ 0)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (ℓT : (Fin nx → ℝ) → ℝ)
    (xHat0 : Fin nx → ℝ) (uPast : ℕ → (Fin nu → ℝ)) (yMeas : ℕ → (Fin ny → ℝ))
    (P : Matrix (Fin nx) (Fin nx) ℝ) (hP : P.IsSymm)
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (hQ : ∀ j < T, (Q (j + 1)).IsSymm)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ) (hR : ∀ j ∈ Finset.Icc 1 t, (R j).IsSymm)
    (z : TrajectoryVec T t nx nu)
    (x : ℕ → (Fin nx → ℝ))
    (hx : ∀ k (hk : k < T + 1), x k = unpackState z ⟨k, hk⟩)
    (u : ℕ → (Fin nu → ℝ))
    (huPast : ∀ j, j < t → u j = uPast j)
    (huFut : ∀ j (hjt : t ≤ j) (hjT : j < T),
      u j = unpackControl z ⟨j - t, by omega⟩)
    (hf : ∀ j < T, ContDiffAt ℝ 2 (fun p : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ f j p.1 p.2)
      (x j, u j))
    (hh : ∀ j ∈ Finset.Icc 1 t, ContDiffAt ℝ 2 (h j) (x j))
    (hℓ : ∀ j < T, ContDiffAt ℝ 2 (fun p : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ ℓ j p.1 p.2)
      (x j, u j))
    (hℓT : ContDiffAt ℝ 2 ℓT (x T))
    (p w : TrajectoryVec T t nx nu) :
    fderiv ℝ (fderiv ℝ (trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R)) z p w =
      (∑ k : Fin (T + 1),
        blockHessActionX T t μ f h ℓ ℓT yMeas P Q R x u
          (fun j ↦ if hj : j < T + 1 then unpackState p ⟨j, hj⟩ else 0)
          (fun j ↦ if hj : t ≤ j ∧ j < T then unpackControl p ⟨j - t, by omega⟩ else 0)
          k.val ⬝ᵥ unpackState w k) +
      (∑ m : Fin (T - t),
        blockHessActionU μ f ℓ Q x u
          (fun j ↦ if hj : j < T + 1 then unpackState p ⟨j, hj⟩ else 0)
          (fun j ↦ if hj : t ≤ j ∧ j < T then unpackControl p ⟨j - t, by omega⟩ else 0)
          (t + m.val) ⬝ᵥ unpackControl w m) := by
  let sx := stateBlockCLM T t nx nu
  let lu := ctrlBlockCLM T t nx nu
  let su := ctrlAffineMap T t nx nu uPast
  have hsx_z : ∀ k (hk : k < T + 1), sx k z = x k := fun k hk ↦ by
    simp [sx, stateBlockCLM, hk, hx k hk]
  have hsu_z : ∀ j < T, su j z = u j := fun j hj ↦ by
    dsimp [su, ctrlAffineMap]
    by_cases hjt : j < t
    · rw [ite_eq_left hjt, huPast j hjt]
    · have hle : t ≤ j := Nat.le_of_not_lt hjt
      rw [ite_eq_right hjt]
      simp [ctrlBlockCLM, hjt, hj, huFut j hle hj]
  -- Step 1: On a neighborhood of `z`, `fderiv ℝ J z'` equals the expanded block gradient `G z'`.
  let G : TrajectoryVec T t nx nu → (TrajectoryVec T t nx nu →L[ℝ] ℝ) := fun z' ↦
    (∑ j ∈ Finset.range T,
      (dotFormCLM (sx j) (costGradX ℓ (fun i ↦ sx i z') (fun i ↦ su i z') j) +
       dotFormCLM (lu j) (costGradU ℓ (fun i ↦ sx i z') (fun i ↦ su i z') j))) +
    dotFormCLM (sx T) (termGradX ℓT (sx T z')) -
    dotFormCLM (sx 0) (μ⁻¹ • (P⁻¹ *ᵥ (sx 0 z' - xHat0))) +
    (∑ j ∈ Finset.Icc 1 t,
      dotFormCLM (sx j)
        (μ⁻¹ • ((measJacX h (fun i ↦ sx i z') j)ᵀ *ᵥ
          ((R j)⁻¹ *ᵥ measDefect h yMeas (fun i ↦ sx i z') j)))) -
    (∑ j ∈ Finset.range T,
      dotFormCLM (sx (j + 1))
        (μ⁻¹ • ((Q (j + 1))⁻¹ *ᵥ stateDefect f (fun i ↦ sx i z') (fun i ↦ su i z') j))) +
    (∑ j ∈ Finset.range T,
      dotFormCLM (sx j)
        (μ⁻¹ • ((dynJacX f (fun i ↦ sx i z') (fun i ↦ su i z') j)ᵀ *ᵥ
          ((Q (j + 1))⁻¹ *ᵥ stateDefect f (fun i ↦ sx i z') (fun i ↦ su i z') j)))) +
    (∑ j ∈ Finset.range T,
      dotFormCLM (lu j)
        (μ⁻¹ • ((dynJacU f (fun i ↦ sx i z') (fun i ↦ su i z') j)ᵀ *ᵥ
          ((Q (j + 1))⁻¹ *ᵥ stateDefect f (fun i ↦ sx i z') (fun i ↦ su i z') j))))
  have hev_G : fderiv ℝ (trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R) =ᶠ[𝓝 z] G := by
    have hcont_pair : ∀ j < T, ContinuousAt (fun z' ↦ (sx j z', su j z')) z := fun j _ ↦
      (sx j).continuous.continuousAt.prodMk
        (hasFDerivAt_ctrlAffineMap T t nx nu uPast j z).continuousAt
    filter_upwards [
      Filter.eventually_all_finset (Finset.range T) |>.mpr fun j hj ↦
        eventually_differentiableAt_of_contDiffAt (hf j (Finset.mem_range.mp hj))
          (hcont_pair j (Finset.mem_range.mp hj))
          (Prod.ext (hsx_z j (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)))
            (hsu_z j (Finset.mem_range.mp hj))),
      Filter.eventually_all_finset (Finset.range T) |>.mpr fun j hj ↦
        eventually_differentiableAt_of_contDiffAt (hℓ j (Finset.mem_range.mp hj))
          (hcont_pair j (Finset.mem_range.mp hj))
          (Prod.ext (hsx_z j (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)))
            (hsu_z j (Finset.mem_range.mp hj))),
      Filter.eventually_all_finset (Finset.Icc 1 t) |>.mpr fun j hj ↦
        eventually_differentiableAt_of_contDiffAt (hh j hj)
          (sx j).continuous.continuousAt (hsx_z j (by have := (Finset.mem_Icc.mp hj).2; omega)),
      eventually_differentiableAt_of_contDiffAt hℓT
        (sx T).continuous.continuousAt (hsx_z T (Nat.lt_succ_self T))] with z' hf' hℓ' hh' hℓT'
    have hgrad := hasFDerivAt_trajObjective_eq_blockGrad ht μ hμ f h ℓ ℓT xHat0 uPast yMeas
      P hP Q hQ R hR z' (fun i ↦ sx i z')
      (fun k hk ↦ by simp [sx, stateBlockCLM, hk])
      (fun i ↦ su i z')
      (fun j hjt ↦ by simp [su, ctrlAffineMap, hjt])
      (fun j hjt hjT ↦ by
        have hjlt : ¬ j < t := Nat.not_lt.mpr hjt
        simp [su, ctrlAffineMap, ctrlBlockCLM, hjlt, hjT])
      (fun j hjT ↦ hf' j (Finset.mem_range.mpr hjT)) hh'
      (fun j hjT ↦ hℓ' j (Finset.mem_range.mpr hjT)) hℓT'
    rw [hgrad.fderiv]
    exact blockGradCLM_eq_expanded ht μ f h ℓ ℓT xHat0 yMeas P Q R
      (fun i ↦ sx i z') (fun i ↦ su i z')
  rw [hev_G.fderiv_eq]
  -- Step 2: Differentiate `G` at `z` piece by piece.
  let mulR : ∀ j : ℕ, (Fin ny → ℝ) →L[ℝ] (Fin ny → ℝ) := fun j ↦
    LinearMap.toContinuousLinearMap ((R j)⁻¹).mulVecLin
  let mulQ : ∀ j : ℕ, (Fin nx → ℝ) →L[ℝ] (Fin nx → ℝ) := fun j ↦
    LinearMap.toContinuousLinearMap ((Q j)⁻¹).mulVecLin
  let mulP : (Fin nx → ℝ) →L[ℝ] (Fin nx → ℝ) :=
    LinearMap.toContinuousLinearMap (P⁻¹).mulVecLin
  let matCLM : ∀ {n p : ℕ}, Matrix (Fin n) (Fin p) ℝ → (Fin p → ℝ) →L[ℝ] (Fin n → ℝ) :=
    fun M ↦ LinearMap.toContinuousLinearMap M.mulVecLin
  -- Piece 1: stage cost gradients `costGradX` and `costGradU`
  have hd_cost : HasFDerivAt
      (fun z' ↦ ∑ j ∈ Finset.range T,
        (dotFormCLM (sx j) (costGradX ℓ (fun i ↦ sx i z') (fun i ↦ su i z') j) +
         dotFormCLM (lu j) (costGradU ℓ (fun i ↦ sx i z') (fun i ↦ su i z') j)))
      (∑ j ∈ Finset.range T,
        ((dotFormCLM (sx j)).comp
            ((matCLM (selfHess (fun y ↦ ℓ j y (u j)) (x j))).comp (sx j) +
             (matCLM (crossHess (ℓ j) (x j) (u j))).comp (lu j)) +
         (dotFormCLM (lu j)).comp
            ((matCLM ((crossHess (ℓ j) (x j) (u j))ᵀ)).comp (sx j) +
             (matCLM (selfHess (fun v ↦ ℓ j (x j) v) (u j))).comp (lu j)))) z := by
    refine hasFDerivAt_finset_sum fun j hj ↦ ?_
    have hjT := Finset.mem_range.mp hj
    have hgx := hasFDerivAt_partialGradX (hℓ j hjT)
      (sx j).hasFDerivAt (hsx_z j (Nat.lt_succ_of_lt hjT))
      (hasFDerivAt_ctrlAffineMap T t nx nu uPast j z) (hsu_z j hjT)
    have hgu := hasFDerivAt_partialGradU (hℓ j hjT)
      (sx j).hasFDerivAt (hsx_z j (Nat.lt_succ_of_lt hjT))
      (hasFDerivAt_ctrlAffineMap T t nx nu uPast j z) (hsu_z j hjT)
    exact (hasFDerivAt_dotFormCLM (sx j) hgx).add (hasFDerivAt_dotFormCLM (lu j) hgu)
  -- Piece 2: terminal gradient `termGradX`
  have hd_term : HasFDerivAt
      (fun z' ↦ dotFormCLM (sx T) (termGradX ℓT (sx T z')))
      ((dotFormCLM (sx T)).comp ((matCLM (termHessXX ℓT (x T))).comp (sx T))) z := by
    have h1 : HasFDerivAt (vecGrad ℓT) (matCLM (termHessXX ℓT (x T))) (sx T z) := by
      rw [hsx_z T (Nat.lt_succ_self T)]
      exact hasFDerivAt_vecGrad_univar hℓT
    exact hasFDerivAt_dotFormCLM (sx T) (h1.comp z (sx T).hasFDerivAt)
  -- Piece 3: prior gradient
  have hd_prior : HasFDerivAt
      (fun z' ↦ dotFormCLM (sx 0) (μ⁻¹ • (P⁻¹ *ᵥ (sx 0 z' - xHat0))))
      ((dotFormCLM (sx 0)).comp (μ⁻¹ • (mulP.comp (sx 0)))) z :=
    hasFDerivAt_dotFormCLM (sx 0)
      ((mulP.hasFDerivAt.comp z ((sx 0).hasFDerivAt.sub_const xHat0)).const_smul μ⁻¹)
  -- Piece 4: measurement terms (`j ∈ Icc 1 t`)
  have hd_meas : HasFDerivAt
      (fun z' ↦ ∑ j ∈ Finset.Icc 1 t,
        dotFormCLM (sx j)
          (μ⁻¹ • ((measJacX h (fun i ↦ sx i z') j)ᵀ *ᵥ
            ((R j)⁻¹ *ᵥ measDefect h yMeas (fun i ↦ sx i z') j))))
      (∑ j ∈ Finset.Icc 1 t,
        (dotFormCLM (sx j)).comp
          (μ⁻¹ •
            ((matCLM (Matrix.of fun a b ↦
                ((R j)⁻¹ *ᵥ measDefect h yMeas x j) ⬝ᵥ
                  fderiv ℝ (fun y ↦ fderiv ℝ (h j) y (Pi.single b 1)) (x j)
                    (Pi.single a 1))).comp (sx j) -
             (matCLM ((measJacX h x j)ᵀ)).comp
               ((mulR j).comp ((matCLM (measJacX h x j)).comp (sx j)))))) z := by
    refine hasFDerivAt_finset_sum fun j hj ↦ ?_
    have hjIcc := Finset.mem_Icc.mp hj
    have hjT : j < T + 1 := by omega
    have hγ_deriv : HasFDerivAt (fun z' ↦ (R j)⁻¹ *ᵥ measDefect h yMeas (fun i ↦ sx i z') j)
        (-((mulR j).comp ((matCLM (measJacX h x j)).comp (sx j)))) z := by
      have hh_diff : HasFDerivAt (h j) (fderiv ℝ (h j) (x j)) (sx j z) := by
        rw [hsx_z j hjT]; exact ((hh j hj).differentiableAt two_ne_zero).hasFDerivAt
      refine ((mulR j).hasFDerivAt.comp z
        ((hh_diff.comp z (sx j).hasFDerivAt).const_sub (yMeas j))).congr_fderiv ?_
      ext q
      rw [measJacX_def]
      simp [matCLM, mulR]
    have hprod := hasFDerivAt_vecJac_transpose_mulVec (hh j hj) (sx j).hasFDerivAt
      (hsx_z j hjT) hγ_deriv
    refine hasFDerivAt_dotFormCLM (sx j) ((hprod.const_smul μ⁻¹).congr_fderiv ?_)
    ext q
    simp only [smul_apply, add_apply, sub_apply, matCLM, neg_apply, measJacX_def,
      ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap', mulVecLin_apply]
    have hγ_z : (R j)⁻¹ *ᵥ measDefect h yMeas (fun i ↦ sx i z) j =
        (R j)⁻¹ *ᵥ measDefect h yMeas x j := by
      rw [measDefect_def, measDefect_def, hsx_z j hjT]
    rw [hγ_z, sub_eq_add_neg, mulVec_neg]
  -- Helper: derivative of `w_j(z') = sx (j + 1) z' - f j (sx j z') (su j z')` for `j < T`
  have hw_deriv : ∀ j (hjT : j < T),
      HasFDerivAt (fun z' ↦ stateDefect f (fun i ↦ sx i z') (fun i ↦ su i z') j)
        (sx (j + 1) -
          ((matCLM (dynJacX f x u j)).comp (sx j) +
           (matCLM (dynJacU f x u j)).comp (lu j))) z := by
    intro j hjT
    have hf_diff : HasFDerivAt (fun q : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ f j q.1 q.2)
        (fderiv ℝ (fun q : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ f j q.1 q.2) (x j, u j))
        (sx j z, su j z) := by
      rw [hsx_z j (Nat.lt_succ_of_lt hjT), hsu_z j hjT]
      exact ((hf j hjT).differentiableAt two_ne_zero).hasFDerivAt
    have hcomp := hf_diff.comp z
      ((sx j).hasFDerivAt.prodMk (hasFDerivAt_ctrlAffineMap T t nx nu uPast j z))
    refine ((sx (j + 1)).hasFDerivAt.sub hcomp).congr_fderiv ?_
    ext q
    simp only [sub_apply, add_apply, matCLM, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, LinearMap.coe_toContinuousLinearMap', mulVecLin_apply]
    have hsplit_q : (sx j q, lu j q) = (sx j q, 0) + (0, lu j q) := by ext <;> simp
    rw [hsplit_q, map_add]
    have hf_diff0 : HasFDerivAt (fun pq : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ f j pq.1 pq.2)
        (fderiv ℝ (fun pq : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ f j pq.1 pq.2) (x j, u j))
        (x j, u j) :=
      ((hf j hjT).differentiableAt two_ne_zero).hasFDerivAt
    have hdx : fderiv ℝ (fun y ↦ f j y (u j)) (x j) =
        (fderiv ℝ (fun pq : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ f j pq.1 pq.2) (x j, u j)).comp
          (ContinuousLinearMap.inl ℝ (Fin nx → ℝ) (Fin nu → ℝ)) := by
      have h1' : HasFDerivAt (fun y : Fin nx → ℝ ↦ (y, u j))
          (ContinuousLinearMap.inl ℝ (Fin nx → ℝ) (Fin nu → ℝ)) (x j) :=
        (hasFDerivAt_id (x j)).prodMk (hasFDerivAt_const (u j) (x j))
      exact (hf_diff0.comp (x j) h1').fderiv
    have hdu : fderiv ℝ (fun v ↦ f j (x j) v) (u j) =
        (fderiv ℝ (fun pq : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ f j pq.1 pq.2) (x j, u j)).comp
          (ContinuousLinearMap.inr ℝ (Fin nx → ℝ) (Fin nu → ℝ)) := by
      have h2' : HasFDerivAt (fun v : Fin nu → ℝ ↦ (x j, v))
          (ContinuousLinearMap.inr ℝ (Fin nx → ℝ) (Fin nu → ℝ)) (u j) :=
        (hasFDerivAt_const (x j) (u j)).prodMk (hasFDerivAt_id (u j))
      exact (hf_diff0.comp (u j) h2').fderiv
    have hgx : dynJacX f x u j *ᵥ sx j q =
        fderiv ℝ (fun y ↦ f j y (u j)) (x j) (sx j q) := by rw [dynJacX_def]; simp
    have hgu : dynJacU f x u j *ᵥ lu j q =
        fderiv ℝ (fun v ↦ f j (x j) v) (u j) (lu j q) := by rw [dynJacU_def]; simp
    rw [hgx, hgu, hdx, hdu]
    simp [ContinuousLinearMap.inl, ContinuousLinearMap.inr]
  have hw_z : ∀ j (hjT : j < T),
      (Q (j + 1))⁻¹ *ᵥ stateDefect f (fun i ↦ sx i z) (fun i ↦ su i z) j =
      (Q (j + 1))⁻¹ *ᵥ stateDefect f x u j := fun j hjT ↦ by
    rw [stateDefect_def, stateDefect_def, hsx_z (j + 1) (Nat.succ_lt_succ hjT),
      hsx_z j (Nat.lt_succ_of_lt hjT), hsu_z j hjT]
  -- Piece 5a: process penalty `x_{j+1}` term
  have hd_proc_next : HasFDerivAt
      (fun z' ↦ ∑ j ∈ Finset.range T,
        dotFormCLM (sx (j + 1))
          (μ⁻¹ • ((Q (j + 1))⁻¹ *ᵥ stateDefect f (fun i ↦ sx i z') (fun i ↦ su i z') j)))
      (∑ j ∈ Finset.range T,
        (dotFormCLM (sx (j + 1))).comp
          (μ⁻¹ • ((mulQ (j + 1)).comp
            (sx (j + 1) -
              ((matCLM (dynJacX f x u j)).comp (sx j) +
               (matCLM (dynJacU f x u j)).comp (lu j)))))) z := by
    refine hasFDerivAt_finset_sum fun j hj ↦ ?_
    have hjT := Finset.mem_range.mp hj
    exact hasFDerivAt_dotFormCLM (sx (j + 1))
      (((mulQ (j + 1)).hasFDerivAt.comp z (hw_deriv j hjT)).const_smul μ⁻¹)
  -- Piece 5b: process penalty `(dynJacX)^T` term
  have hd_proc_x : HasFDerivAt
      (fun z' ↦ ∑ j ∈ Finset.range T,
        dotFormCLM (sx j)
          (μ⁻¹ • ((dynJacX f (fun i ↦ sx i z') (fun i ↦ su i z') j)ᵀ *ᵥ
            ((Q (j + 1))⁻¹ *ᵥ stateDefect f (fun i ↦ sx i z') (fun i ↦ su i z') j))))
      (∑ j ∈ Finset.range T,
        (dotFormCLM (sx j)).comp
          (μ⁻¹ •
            ((matCLM (Matrix.of fun a b ↦
                ((Q (j + 1))⁻¹ *ᵥ stateDefect f x u j) ⬝ᵥ
                  fderiv ℝ (fun y₁ ↦ fderiv ℝ (fun y₂ ↦ f j y₂ (u j)) y₁ (Pi.single b 1))
                    (x j) (Pi.single a 1))).comp (sx j) +
             (matCLM (Matrix.of fun a b ↦
                ((Q (j + 1))⁻¹ *ᵥ stateDefect f x u j) ⬝ᵥ
                  vecTensor2 (f j) (x j) (u j) a b)).comp (lu j) +
             (matCLM ((dynJacX f x u j)ᵀ)).comp
               ((mulQ (j + 1)).comp
                 (sx (j + 1) -
                   ((matCLM (dynJacX f x u j)).comp (sx j) +
                    (matCLM (dynJacU f x u j)).comp (lu j))))))) z := by
    refine hasFDerivAt_finset_sum fun j hj ↦ ?_
    have hjT := Finset.mem_range.mp hj
    have hprod := hasFDerivAt_partialJacX_transpose_mulVec (hf j hjT)
      (sx j).hasFDerivAt (hsx_z j (Nat.lt_succ_of_lt hjT))
      (hasFDerivAt_ctrlAffineMap T t nx nu uPast j z) (hsu_z j hjT)
      ((mulQ (j + 1)).hasFDerivAt.comp z (hw_deriv j hjT))
    refine hasFDerivAt_dotFormCLM (sx j) ((hprod.const_smul μ⁻¹).congr_fderiv ?_)
    ext q
    simp only [smul_apply, add_apply, matCLM, mulQ, Function.comp_apply,
      ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap', mulVecLin_apply]
    rw [hw_z j hjT]
    rfl
  -- Piece 5c: process penalty `(dynJacU)^T` term
  have hd_proc_u : HasFDerivAt
      (fun z' ↦ ∑ j ∈ Finset.range T,
        dotFormCLM (lu j)
          (μ⁻¹ • ((dynJacU f (fun i ↦ sx i z') (fun i ↦ su i z') j)ᵀ *ᵥ
            ((Q (j + 1))⁻¹ *ᵥ stateDefect f (fun i ↦ sx i z') (fun i ↦ su i z') j))))
      (∑ j ∈ Finset.range T,
        (dotFormCLM (lu j)).comp
          (μ⁻¹ •
            ((matCLM ((Matrix.of fun a b ↦
                ((Q (j + 1))⁻¹ *ᵥ stateDefect f x u j) ⬝ᵥ
                  vecTensor2 (f j) (x j) (u j) a b)ᵀ)).comp (sx j) +
             (matCLM (Matrix.of fun a b ↦
                ((Q (j + 1))⁻¹ *ᵥ stateDefect f x u j) ⬝ᵥ
                  fderiv ℝ (fun v₁ ↦ fderiv ℝ (fun v₂ ↦ f j (x j) v₂) v₁ (Pi.single b 1))
                    (u j) (Pi.single a 1))).comp (lu j) +
             (matCLM ((dynJacU f x u j)ᵀ)).comp
               ((mulQ (j + 1)).comp
                 (sx (j + 1) -
                   ((matCLM (dynJacX f x u j)).comp (sx j) +
                    (matCLM (dynJacU f x u j)).comp (lu j))))))) z := by
    refine hasFDerivAt_finset_sum fun j hj ↦ ?_
    have hjT := Finset.mem_range.mp hj
    have hprod := hasFDerivAt_partialJacU_transpose_mulVec (hf j hjT)
      (sx j).hasFDerivAt (hsx_z j (Nat.lt_succ_of_lt hjT))
      (hasFDerivAt_ctrlAffineMap T t nx nu uPast j z) (hsu_z j hjT)
      ((mulQ (j + 1)).hasFDerivAt.comp z (hw_deriv j hjT))
    refine hasFDerivAt_dotFormCLM (lu j) ((hprod.const_smul μ⁻¹).congr_fderiv ?_)
    ext q
    simp only [smul_apply, add_apply, matCLM, mulQ, Function.comp_apply,
      ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap', mulVecLin_apply]
    rw [hw_z j hjT]
    rfl
  -- Assemble total derivative of `G` at `z`
  have hd_G : HasFDerivAt G _ z := (((((hd_cost.add hd_term).sub hd_prior).add hd_meas).sub
    hd_proc_next).add hd_proc_x).add hd_proc_u
  rw [hd_G.fderiv]
  -- Step 3: Evaluate at `(p, w)` and regroup into `blockHessActionX` and `blockHessActionU`.
  let px : ℕ → (Fin nx → ℝ) := fun j ↦
    if hj : j < T + 1 then unpackState p ⟨j, hj⟩ else 0
  let pu : ℕ → (Fin nu → ℝ) := fun j ↦
    if hj : t ≤ j ∧ j < T then unpackControl p ⟨j - t, by omega⟩ else 0
  have hsx_p : ∀ k, sx k p = px k := fun _ ↦ rfl
  have hlu_p : ∀ j (hjT : j < T), lu j p = pu j := fun j hjT ↦ by
    by_cases hjt : j < t
    · have hnot : ¬ (t ≤ j ∧ j < T) := by omega
      simp [lu, ctrlBlockCLM, pu, hjt, hnot]
    · have hyes : t ≤ j ∧ j < T := ⟨Nat.le_of_not_lt hjt, hjT⟩
      simp [lu, ctrlBlockCLM, pu, hjt, hjT, hyes]
  simp only [add_apply, sub_apply, sum_apply, ContinuousLinearMap.comp_apply,
    smul_apply, dotFormCLM_apply, matCLM,
    LinearMap.coe_toContinuousLinearMap', mulVecLin_apply, mulR, mulQ, mulP, hsx_p]
  -- Convert RHS `Fin (T + 1)` and `Fin (T - t)` sums to `Finset.range` sums
  have hrhs_x : ∑ k : Fin (T + 1),
      blockHessActionX T t μ f h ℓ ℓT yMeas P Q R x u px pu k.val ⬝ᵥ unpackState w k =
      ∑ k ∈ Finset.range (T + 1),
        blockHessActionX T t μ f h ℓ ℓT yMeas P Q R x u px pu k ⬝ᵥ sx k w := by
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦
      blockHessActionX T t μ f h ℓ ℓT yMeas P Q R x u px pu k ⬝ᵥ sx k w)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [sx, stateBlockCLM, k.isLt]
  rw [hrhs_x, sum_fin_ctrl_eq_sum_range ht (blockHessActionU μ f ℓ Q x u px pu) w]
  -- Expand `∑ k ∈ range (T + 1), blockHessActionX ... k ⬝ᵥ sx k w`
  have hsum_blockX : ∑ k ∈ Finset.range (T + 1),
      blockHessActionX T t μ f h ℓ ℓT yMeas P Q R x u px pu k ⬝ᵥ sx k w =
      (∑ k ∈ Finset.range T,
        (augCostHessXX t μ f h ℓ yMeas Q R x u k *ᵥ px k +
          (if t ≤ k then augCostHessXU μ f ℓ Q x u k *ᵥ pu k else 0)) ⬝ᵥ sx k w) +
      (termHessXXAug T t μ h ℓT yMeas R (x T) *ᵥ px T) ⬝ᵥ sx T w -
      (μ⁻¹ • (P⁻¹ *ᵥ px 0)) ⬝ᵥ sx 0 w +
      (∑ k ∈ Finset.range T,
        (μ⁻¹ • ((Q (k + 1))⁻¹ *ᵥ
          (dynJacX f x u k *ᵥ px k +
            (if t ≤ k then dynJacU f x u k *ᵥ pu k else 0) - px (k + 1)))) ⬝ᵥ sx (k + 1) w) -
      (∑ k ∈ Finset.Icc 1 t,
        (μ⁻¹ • ((measJacX h x k)ᵀ *ᵥ ((R k)⁻¹ *ᵥ (measJacX h x k *ᵥ px k)))) ⬝ᵥ sx k w) -
      (∑ k ∈ Finset.range T,
        (μ⁻¹ • ((dynJacX f x u k)ᵀ *ᵥ ((Q (k + 1))⁻¹ *ᵥ
          (dynJacX f x u k *ᵥ px k +
            (if t ≤ k then dynJacU f x u k *ᵥ pu k else 0) - px (k + 1))))) ⬝ᵥ sx k w) := by
    have hblock_exp : ∀ k ∈ Finset.range (T + 1),
        blockHessActionX T t μ f h ℓ ℓT yMeas P Q R x u px pu k ⬝ᵥ sx k w =
        (if k = T then (termHessXXAug T t μ h ℓT yMeas R (x T) *ᵥ px T) ⬝ᵥ sx T w
          else (augCostHessXX t μ f h ℓ yMeas Q R x u k *ᵥ px k +
            (if t ≤ k then augCostHessXU μ f ℓ Q x u k *ᵥ pu k else 0)) ⬝ᵥ sx k w -
            (μ⁻¹ • ((dynJacX f x u k)ᵀ *ᵥ ((Q (k + 1))⁻¹ *ᵥ
              (dynJacX f x u k *ᵥ px k +
                (if t ≤ k then dynJacU f x u k *ᵥ pu k else 0) - px (k + 1))))) ⬝ᵥ sx k w) +
        (if k = 0 then -(μ⁻¹ • (P⁻¹ *ᵥ px 0)) ⬝ᵥ sx 0 w
          else (μ⁻¹ • ((Q k)⁻¹ *ᵥ
            (dynJacX f x u (k - 1) *ᵥ px (k - 1) +
              (if t ≤ k - 1 then dynJacU f x u (k - 1) *ᵥ pu (k - 1) else 0) - px k))) ⬝ᵥ
              sx k w) -
        (if 1 ≤ k ∧ k ≤ t then
          (μ⁻¹ • ((measJacX h x k)ᵀ *ᵥ ((R k)⁻¹ *ᵥ (measJacX h x k *ᵥ px k)))) ⬝ᵥ sx k w
          else 0) := by
      intro k _
      rw [blockHessActionX_def]
      split_ifs <;> {
        try subst k
        try subst T
        dsimp only
        simp only [add_zero, zero_add, neg_smul, mulVec_mulVec, sub_dotProduct, add_dotProduct,
          neg_dotProduct, smul_dotProduct, smul_eq_mul, sub_zero]
        first | done | ring
      }
    rw [Finset.sum_congr rfl hblock_exp, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      sum_range_succ_ite_eq, sum_range_succ'_ite_zero, sum_range_succ_ite_Icc ht,
      Finset.sum_sub_distrib]
    simp only [Nat.add_sub_cancel, neg_dotProduct]
    ring
  rw [hsum_blockX]
  -- Split `Icc 1 t` measurement terms into `j < T` (absorbed into `augCostHessXX`) and `j = T`
  -- (absorbed into `termHessXXAug` when `1 ≤ T ∧ T ≤ t`).
  have hmeas_split : ∑ j ∈ Finset.Icc 1 t,
      (μ⁻¹ •
        ((Matrix.of fun a b ↦
          ((R j)⁻¹ *ᵥ measDefect h yMeas x j) ⬝ᵥ
            fderiv ℝ (fun y ↦ fderiv ℝ (h j) y (Pi.single b 1)) (x j) (Pi.single a 1)) *ᵥ px j -
          (measJacX h x j)ᵀ *ᵥ ((R j)⁻¹ *ᵥ (measJacX h x j *ᵥ px j)))) ⬝ᵥ sx j w =
      (∑ j ∈ Finset.range T,
        ((if 1 ≤ j ∧ j ≤ t then
          Matrix.of fun a b ↦
            μ⁻¹ * (measDefect h yMeas x j ⬝ᵥ ((R j)⁻¹ *ᵥ
              fderiv ℝ (fun z₁ ↦ fderiv ℝ (h j) z₁ (Pi.single b 1)) (x j) (Pi.single a 1)))
          else 0) *ᵥ px j) ⬝ᵥ sx j w) +
      ((if 1 ≤ T ∧ T ≤ t then
        Matrix.of fun a b ↦
          μ⁻¹ * (measDefect h yMeas (fun _ ↦ x T) T ⬝ᵥ ((R T)⁻¹ *ᵥ
            fderiv ℝ (fun z₁ ↦ fderiv ℝ (h T) z₁ (Pi.single b 1)) (x T) (Pi.single a 1)))
        else 0) *ᵥ px T) ⬝ᵥ sx T w -
      ∑ j ∈ Finset.Icc 1 t,
        (μ⁻¹ • ((measJacX h x j)ᵀ *ᵥ ((R j)⁻¹ *ᵥ (measJacX h x j *ᵥ px j)))) ⬝ᵥ sx j w := by
    have hsplit1 : ∑ j ∈ Finset.Icc 1 t,
        (μ⁻¹ •
          ((Matrix.of fun a b ↦
            ((R j)⁻¹ *ᵥ measDefect h yMeas x j) ⬝ᵥ
              fderiv ℝ (fun y ↦ fderiv ℝ (h j) y (Pi.single b 1)) (x j) (Pi.single a 1)) *ᵥ px j -
            (measJacX h x j)ᵀ *ᵥ ((R j)⁻¹ *ᵥ (measJacX h x j *ᵥ px j)))) ⬝ᵥ sx j w =
        (∑ j ∈ Finset.Icc 1 t,
          (μ⁻¹ • ((Matrix.of fun a b ↦
            ((R j)⁻¹ *ᵥ measDefect h yMeas x j) ⬝ᵥ
              fderiv ℝ (fun y ↦ fderiv ℝ (h j) y (Pi.single b 1)) (x j) (Pi.single a 1)) *ᵥ
            px j)) ⬝ᵥ
            sx j w) -
        (∑ j ∈ Finset.Icc 1 t,
          (μ⁻¹ • ((measJacX h x j)ᵀ *ᵥ ((R j)⁻¹ *ᵥ (measJacX h x j *ᵥ px j)))) ⬝ᵥ sx j w) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_sub, sub_dotProduct]
    rw [hsplit1]
    congr 1
    have hIcc_eq : ∑ j ∈ Finset.Icc 1 t,
        (μ⁻¹ • ((Matrix.of fun a b ↦
          ((R j)⁻¹ *ᵥ measDefect h yMeas x j) ⬝ᵥ
            fderiv ℝ (fun y ↦ fderiv ℝ (h j) y (Pi.single b 1)) (x j) (Pi.single a 1)) *ᵥ px j)) ⬝ᵥ
          sx j w =
        ∑ j ∈ Finset.range (T + 1),
          (if 1 ≤ j ∧ j ≤ t then
            ((Matrix.of fun a b ↦
              μ⁻¹ * (measDefect h yMeas x j ⬝ᵥ ((R j)⁻¹ *ᵥ
                fderiv ℝ (fun z₁ ↦ fderiv ℝ (h j) z₁ (Pi.single b 1)) (x j) (Pi.single a 1)))) *ᵥ
              px j) ⬝ᵥ sx j w
          else 0) := by
      rw [sum_range_succ_ite_Icc ht]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [smul_invSymm_matrix_of_mulVec μ (R j) (hR j hj)]
    rw [hIcc_eq, Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hm : 1 ≤ j ∧ j ≤ t <;> simp [hm]
    · by_cases hmT : 1 ≤ T ∧ T ≤ t
      · rw [ite_eq_left hmT, ite_eq_left hmT, measDefect_def, measDefect_def]
      · rw [ite_eq_right hmT, ite_eq_right hmT, zero_mulVec, zero_dotProduct]
  rw [hmeas_split]
  -- Match remaining `Finset.range T` terms pointwise for each `j < T`
  have htermT_match : (termHessXX ℓT (x T) *ᵥ px T) ⬝ᵥ sx T w +
      ((if 1 ≤ T ∧ T ≤ t then
        Matrix.of fun a b ↦
          μ⁻¹ * (measDefect h yMeas (fun _ ↦ x T) T ⬝ᵥ ((R T)⁻¹ *ᵥ
            fderiv ℝ (fun z₁ ↦ fderiv ℝ (h T) z₁ (Pi.single b 1)) (x T) (Pi.single a 1)))
        else 0) *ᵥ px T) ⬝ᵥ sx T w =
      (termHessXXAug T t μ h ℓT yMeas R (x T) *ᵥ px T) ⬝ᵥ sx T w := by
    rw [termHessXXAug_def, add_mulVec, add_dotProduct]
  have htermT_assoc : ∀ a b c d e f' g' i' : ℝ,
      a + b - c + (d + e - f') - g' + i' =
      (a + d + i' - g') + (b + e) - c - f' := fun _ _ _ _ _ _ _ _ ↦ by ring
  rw [htermT_assoc, htermT_match]
  have hrange_match : ∀ j ∈ Finset.range T,
      ((selfHess (fun y ↦ ℓ j y (u j)) (x j) *ᵥ px j + crossHess (ℓ j) (x j) (u j) *ᵥ lu j p) ⬝ᵥ
          sx j w +
        ((crossHess (ℓ j) (x j) (u j))ᵀ *ᵥ px j + selfHess (fun v ↦ ℓ j (x j) v) (u j) *ᵥ lu j p) ⬝ᵥ
          lu j w) +
      (μ⁻¹ •
        ((Matrix.of fun a b ↦
          ((Q (j + 1))⁻¹ *ᵥ stateDefect f x u j) ⬝ᵥ
            fderiv ℝ (fun y₁ ↦ fderiv ℝ (fun y₂ ↦ f j y₂ (u j)) y₁ (Pi.single b 1)) (x j)
              (Pi.single a 1)) *ᵥ px j +
          (Matrix.of fun a b ↦
            ((Q (j + 1))⁻¹ *ᵥ stateDefect f x u j) ⬝ᵥ
              vecTensor2 (f j) (x j) (u j) a b) *ᵥ lu j p +
          (dynJacX f x u j)ᵀ *ᵥ ((Q (j + 1))⁻¹ *ᵥ
            (px (j + 1) - (dynJacX f x u j *ᵥ px j + dynJacU f x u j *ᵥ lu j p))))) ⬝ᵥ sx j w +
      (μ⁻¹ •
        (((Matrix.of fun a b ↦
          ((Q (j + 1))⁻¹ *ᵥ stateDefect f x u j) ⬝ᵥ
            vecTensor2 (f j) (x j) (u j) a b)ᵀ) *ᵥ px j +
          (Matrix.of fun a b ↦
            ((Q (j + 1))⁻¹ *ᵥ stateDefect f x u j) ⬝ᵥ
              fderiv ℝ (fun v₁ ↦ fderiv ℝ (fun v₂ ↦ f j (x j) v₂) v₁ (Pi.single b 1)) (u j)
                (Pi.single a 1)) *ᵥ lu j p +
          (dynJacU f x u j)ᵀ *ᵥ ((Q (j + 1))⁻¹ *ᵥ
            (px (j + 1) - (dynJacX f x u j *ᵥ px j + dynJacU f x u j *ᵥ lu j p))))) ⬝ᵥ lu j w +
      ((if 1 ≤ j ∧ j ≤ t then
        Matrix.of fun a b ↦
          μ⁻¹ * (measDefect h yMeas x j ⬝ᵥ ((R j)⁻¹ *ᵥ
            fderiv ℝ (fun z₁ ↦ fderiv ℝ (h j) z₁ (Pi.single b 1)) (x j) (Pi.single a 1)))
        else 0) *ᵥ px j) ⬝ᵥ sx j w -
      (μ⁻¹ • ((Q (j + 1))⁻¹ *ᵥ
        (px (j + 1) - (dynJacX f x u j *ᵥ px j + dynJacU f x u j *ᵥ lu j p)))) ⬝ᵥ
        sx (j + 1) w =
      ((augCostHessXX t μ f h ℓ yMeas Q R x u j *ᵥ px j +
        (if t ≤ j then augCostHessXU μ f ℓ Q x u j *ᵥ pu j else 0)) ⬝ᵥ sx j w -
      (μ⁻¹ • ((dynJacX f x u j)ᵀ *ᵥ ((Q (j + 1))⁻¹ *ᵥ
        (dynJacX f x u j *ᵥ px j +
          (if t ≤ j then dynJacU f x u j *ᵥ pu j else 0) - px (j + 1))))) ⬝ᵥ sx j w) +
      (μ⁻¹ • ((Q (j + 1))⁻¹ *ᵥ
        (dynJacX f x u j *ᵥ px j +
          (if t ≤ j then dynJacU f x u j *ᵥ pu j else 0) - px (j + 1)))) ⬝ᵥ sx (j + 1) w +
      blockHessActionU μ f ℓ Q x u px pu j ⬝ᵥ lu j w := by
    intro j hj
    have hjT := Finset.mem_range.mp hj
    rw [hlu_p j hjT]
    have hpu_ite : ∀ M : Matrix (Fin nx) (Fin nu) ℝ,
        (if t ≤ j then M *ᵥ pu j else 0) = M *ᵥ pu j := fun M ↦ by
      by_cases hjt : t ≤ j
      · simp [hjt]
      · have hpu0 : pu j = 0 := by simp [pu, hjt]
        simp [hjt, hpu0]
    rw [hpu_ite (dynJacU f x u j), hpu_ite (augCostHessXU μ f ℓ Q x u j)]
    have hneg_w : px (j + 1) - (dynJacX f x u j *ᵥ px j + dynJacU f x u j *ᵥ pu j) =
        -(dynJacX f x u j *ᵥ px j + dynJacU f x u j *ᵥ pu j - px (j + 1)) := by abel
    rw [blockHessActionU_def, augCostHessUX_def, augCostHessXX_def, augCostHessXU_def,
      augCostHessUU_def, transpose_add, add_mulVec, add_mulVec, add_mulVec, add_mulVec,
      add_mulVec, smul_add, smul_add, smul_add, smul_add,
      smul_invSymm_matrix_of_mulVec μ (Q (j + 1)) (hQ j hjT),
      smul_invSymm_matrix_of_mulVec μ (Q (j + 1)) (hQ j hjT),
      smul_invSymm_matrix_of_transpose_mulVec μ (Q (j + 1)) (hQ j hjT),
      smul_invSymm_matrix_of_mulVec μ (Q (j + 1)) (hQ j hjT),
      hneg_w, mulVec_neg, mulVec_neg, mulVec_neg, smul_neg, smul_neg, smul_neg]
    simp only [add_dotProduct, sub_dotProduct, neg_dotProduct]
    ring
  have hlhs_reassoc : ∀ x₁ x₂ x₃ x₄ x₅ : ℝ,
      x₁ + x₂ - x₃ - x₄ + x₅ = (x₁ + x₅) + (x₂ - x₃ - x₄) := fun _ _ _ _ _ ↦ by ring
  have hrhs_reassoc : ∀ a b c d e f' g' : ℝ,
      a + b - c + d - e - f' + g' =
      (a - f' + d + g') + (b - c - e) := fun _ _ _ _ _ _ _ ↦ by ring
  rw [hlhs_reassoc, hrhs_reassoc]
  congr 1
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_eq := hrange_match j hj
  dsimp only [lu] at hj_eq
  linarith

private lemma sum_fin_single_dot {N d : ℕ} (g : Fin N → (Fin d → ℝ)) (k₀ : Fin N) (i₀ : Fin d) :
    ∑ k : Fin N, g k ⬝ᵥ (Pi.single k₀ (Pi.single i₀ (1 : ℝ)) : Fin N → (Fin d → ℝ)) k =
      g k₀ i₀ := by
  rw [Finset.sum_eq_single k₀]
  · simp [Pi.single_apply, dotProduct]
  · intro k _ hk; simp [hk]
  · intro hk; exact absurd (Finset.mem_univ k₀) hk

/-- Exact equivalence between the stagewise block Newton linear system
`IsNewtonLinearSystemSolution` (`method.tex:42-51`, with the corrected minus sign) and the
global Fréchet Newton equation `fderiv ℝ (fderiv ℝ J) z p = -fderiv ℝ J z`. -/
theorem isNewtonLinearSystemSolution_iff_fderiv_hessian
    (ht : t ≤ T) (μ : ℝ) (hμ : μ ≠ 0)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (ℓT : (Fin nx → ℝ) → ℝ)
    (xHat0 : Fin nx → ℝ) (uPast : ℕ → (Fin nu → ℝ)) (yMeas : ℕ → (Fin ny → ℝ))
    (P : Matrix (Fin nx) (Fin nx) ℝ) (hP : P.IsSymm)
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (hQ : ∀ j < T, (Q (j + 1)).IsSymm)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ) (hR : ∀ j ∈ Finset.Icc 1 t, (R j).IsSymm)
    (z : TrajectoryVec T t nx nu) (x : ℕ → (Fin nx → ℝ))
    (hx : ∀ k (hk : k < T + 1), x k = unpackState z ⟨k, hk⟩) (u : ℕ → (Fin nu → ℝ))
    (huPast : ∀ j, j < t → u j = uPast j)
    (huFut : ∀ j (hjt : t ≤ j) (hjT : j < T), u j = unpackControl z ⟨j - t, by omega⟩)
    (hf : ∀ j < T, ContDiffAt ℝ 2 (fun p : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ f j p.1 p.2) (x j, u j))
    (hh : ∀ j ∈ Finset.Icc 1 t, ContDiffAt ℝ 2 (h j) (x j))
    (hℓ : ∀ j < T, ContDiffAt ℝ 2 (fun p : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ ℓ j p.1 p.2) (x j, u j))
    (hℓT : ContDiffAt ℝ 2 ℓT (x T)) (p : TrajectoryVec T t nx nu) :
    IsNewtonLinearSystemSolution T t μ f h ℓ ℓT xHat0 yMeas P Q R x u
      (fun j ↦ if hj : j < T + 1 then unpackState p ⟨j, hj⟩ else 0)
      (fun j ↦ if hj : t ≤ j ∧ j < T then unpackControl p ⟨j - t, by omega⟩ else 0) ↔
    fderiv ℝ (fderiv ℝ (trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R)) z p =
      -fderiv ℝ (trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R) z := by
  let px : ℕ → (Fin nx → ℝ) := fun j ↦ if hj : j < T + 1 then unpackState p ⟨j, hj⟩ else 0
  let pu : ℕ → (Fin nu → ℝ) := fun j ↦
    if hj : t ≤ j ∧ j < T then unpackControl p ⟨j - t, by omega⟩ else 0
  have hgrad1 := (hasFDerivAt_trajObjective_eq_blockGrad ht μ hμ f h ℓ ℓT xHat0 uPast yMeas
    P hP Q hQ R hR z x hx u huPast huFut
    (fun j hjT ↦ (hf j hjT).differentiableAt two_ne_zero)
    (fun j hj ↦ (hh j hj).differentiableAt two_ne_zero)
    (fun j hjT ↦ (hℓ j hjT).differentiableAt two_ne_zero)
    (hℓT.differentiableAt two_ne_zero)).fderiv
  have hhess := hessian_trajObjective_eq_blockHessAction ht μ hμ f h ℓ ℓT xHat0 uPast yMeas
    P hP Q hQ R hR z x hx u huPast huFut hf hh hℓ hℓT p
  constructor
  · rintro ⟨hX, hU⟩; ext w; rw [hhess w, neg_apply, hgrad1]
    simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, neg_add_rev]
    have hsumX : ∑ k : Fin (T + 1),
        blockHessActionX T t μ f h ℓ ℓT yMeas P Q R x u px pu k.val ⬝ᵥ unpackState w k =
        -∑ k : Fin (T + 1),
          blockGradX T t μ f h ℓ ℓT xHat0 yMeas P Q R x u k.val ⬝ᵥ unpackState w k := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hX k.val (Nat.le_of_lt_succ k.isLt), neg_dotProduct]
    have hsumU : ∑ m : Fin (T - t),
        blockHessActionU μ f ℓ Q x u px pu (t + m.val) ⬝ᵥ unpackControl w m =
        -∑ m : Fin (T - t),
          blockGradU μ f ℓ Q x u (t + m.val) ⬝ᵥ unpackControl w m := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hm := m.isLt; rw [hU (t + m.val) (Nat.le_add_right t m.val) (by omega), neg_dotProduct]
    rw [hsumX, hsumU]; ring
  · intro hEq; refine ⟨fun k hk ↦ ?_, fun k htk hkT ↦ ?_⟩
    · ext i; let kFin : Fin (T + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
      let w : TrajectoryVec T t nx nu := packTraj (Pi.single kFin (Pi.single i (1 : ℝ))) 0
      have hw_eval := DFunLike.congr_fun hEq w; rw [hhess w, neg_apply, hgrad1] at hw_eval
      simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, w,
        unpackState_packTraj, unpackControl_packTraj, Pi.zero_apply, dotProduct_zero,
        Finset.sum_const_zero, add_zero] at hw_eval
      rw [sum_fin_single_dot (fun k' ↦ blockHessActionX T t μ f h ℓ ℓT yMeas P Q R x u px pu k'.val)
          kFin i,
        sum_fin_single_dot (fun k' ↦ blockGradX T t μ f h ℓ ℓT xHat0 yMeas P Q R x u k'.val)
          kFin i] at hw_eval
      exact hw_eval
    · ext i; let mFin : Fin (T - t) := ⟨k - t, by omega⟩
      have hm_eq : t + mFin.val = k := Nat.add_sub_of_le htk
      let w : TrajectoryVec T t nx nu := packTraj 0 (Pi.single mFin (Pi.single i (1 : ℝ)))
      have hw_eval := DFunLike.congr_fun hEq w; rw [hhess w, neg_apply, hgrad1] at hw_eval
      simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, w,
        unpackState_packTraj, unpackControl_packTraj, Pi.zero_apply, dotProduct_zero,
        Finset.sum_const_zero, zero_add] at hw_eval
      rw [sum_fin_single_dot (fun m' ↦ blockHessActionU μ f ℓ Q x u px pu (t + m'.val))
          mFin i,
        sum_fin_single_dot (fun m' ↦ blockGradU μ f ℓ Q x u (t + m'.val))
          mFin i] at hw_eval
      rw [hm_eq] at hw_eval
      exact hw_eval
end HessianBridges
end Papers.arxiv_2206_11341
