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
public import Papers.arxiv_2206_11341.StagewiseNewton

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stagewise Newton Method: Linear-Quadratic One-Step Exactness

Formalizes the linear-quadratic one-step exactness property (`method.tex:172`) of Armand Jordana,
Bilal Hammoud, Justin Carpentier, and Ludovic Righetti, *Stagewise Newton Method for Dynamic
Game Control with Imperfect State Observation* (`arXiv:2206.11341v1`): for affine dynamics and
observations with symmetric quadratic costs, a single stagewise Newton step from any
nonsingular trajectory reaches an exact stationary point of `trajObjective`.
-/

public section

open Filter Finset Matrix
open scoped Matrix Topology

namespace Papers.arxiv_2206_11341

/-- Linear-quadratic game specification (`method.tex:31-33, 172`): affine dynamics `f_k`, affine
observations `h_k`, and symmetric quadratic stage and terminal costs `ℓ_k, ℓ_T`. -/
@[ext]
structure AffineQuadraticGame (T t nx ny nu : ℕ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (ℓT : (Fin nx → ℝ) → ℝ) : Type where
  /-- State transition matrices `A_k`. -/
  A : ℕ → Matrix (Fin nx) (Fin nx) ℝ
  /-- Control input matrices `B_k`. -/
  B : ℕ → Matrix (Fin nx) (Fin nu) ℝ
  /-- Dynamics affine offsets `c_k`. -/
  c : ℕ → Fin nx → ℝ
  /-- Dynamics affine representation `f_k(x, u) = A_k x + B_k u + c_k`. -/
  hf : ∀ k < T, ∀ x u, f k x u = A k *ᵥ x + B k *ᵥ u + c k
  /-- Observation matrices `H_k`. -/
  H : ℕ → Matrix (Fin ny) (Fin nx) ℝ
  /-- Observation affine offsets `d_k`. -/
  d : ℕ → Fin ny → ℝ
  /-- Observation affine representation `h_k(x) = H_k x + d_k`. -/
  hh : ∀ k ∈ Finset.Icc 1 t, ∀ x, h k x = H k *ᵥ x + d k
  /-- Stage state quadratic weights `L_{xx,k}` (symmetric). -/
  Lxx : ℕ → Matrix (Fin nx) (Fin nx) ℝ
  /-- Stage state-control cross weights `L_{xu,k}`. -/
  Lxu : ℕ → Matrix (Fin nx) (Fin nu) ℝ
  /-- Stage control quadratic weights `L_{uu,k}` (symmetric). -/
  Luu : ℕ → Matrix (Fin nu) (Fin nu) ℝ
  /-- Stage linear state weights `l_{x,k}`. -/
  lx : ℕ → Fin nx → ℝ
  /-- Stage linear control weights `l_{u,k}`. -/
  lu : ℕ → Fin nu → ℝ
  /-- Stage constant offsets `c_{\ell,k}`. -/
  cℓ : ℕ → ℝ
  /-- Symmetry of `L_{xx,k}`. -/
  hLxx_symm : ∀ k < T, (Lxx k).IsSymm
  /-- Symmetry of `L_{uu,k}`. -/
  hLuu_symm : ∀ k < T, (Luu k).IsSymm
  /-- Stage quadratic cost representation. -/
  hℓ : ∀ k < T, ∀ x u,
    ℓ k x u = (1 / 2 : ℝ) * (x ⬝ᵥ (Lxx k *ᵥ x)) + x ⬝ᵥ (Lxu k *ᵥ u) +
      (1 / 2 : ℝ) * (u ⬝ᵥ (Luu k *ᵥ u)) + lx k ⬝ᵥ x + lu k ⬝ᵥ u + cℓ k
  /-- Terminal quadratic weight `L_{xx,T}` (symmetric). -/
  LxxT : Matrix (Fin nx) (Fin nx) ℝ
  /-- Terminal linear weight `l_{x,T}`. -/
  lxT : Fin nx → ℝ
  /-- Terminal constant offset `c_{\ell,T}`. -/
  cℓT : ℝ
  /-- Symmetry of `L_{xx,T}`. -/
  hLxxT_symm : LxxT.IsSymm
  /-- Terminal quadratic cost representation. -/
  hℓT : ∀ x, ℓT x = (1 / 2 : ℝ) * (x ⬝ᵥ (LxxT *ᵥ x)) + lxT ⬝ᵥ x + cℓT

section AffineQuadraticHelpers

private lemma hasFDerivAt_mulVec_add_const {p q : ℕ} (M : Matrix (Fin q) (Fin p) ℝ)
    (b : Fin q → ℝ) (x : Fin p → ℝ) :
    HasFDerivAt (fun z ↦ M *ᵥ z + b) (LinearMap.toContinuousLinearMap (Matrix.mulVecLin M)) x :=
  (LinearMap.toContinuousLinearMap (Matrix.mulVecLin M)).hasFDerivAt.add_const b

private lemma vecJac_mulVec_add_const {p q : ℕ} (M : Matrix (Fin q) (Fin p) ℝ)
    (b : Fin q → ℝ) (x : Fin p → ℝ) :
    vecJac (fun z ↦ M *ᵥ z + b) x = M := by
  rw [vecJac_def, (hasFDerivAt_mulVec_add_const M b x).fderiv]
  ext i j
  rw [stdMatrix_def]; simp [Matrix.mulVec, dotProduct, Pi.single_apply]

private lemma vecSecondDeriv_mulVec_add_const {p q : ℕ} (M : Matrix (Fin q) (Fin p) ℝ)
    (b : Fin q → ℝ) (x : Fin p → ℝ) (u v : Fin p → ℝ) :
    fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ M *ᵥ w + b) z v) x u = 0 := by
  have h1 : (fun z ↦ fderiv ℝ (fun w ↦ M *ᵥ w + b) z v) = fun _ ↦ M *ᵥ v := by
    ext1 z; rw [(hasFDerivAt_mulVec_add_const M b z).fderiv]; rfl
  rw [h1]
  have h0 : HasFDerivAt (fun _ : Fin p → ℝ ↦ M *ᵥ v) (0 : (Fin p → ℝ) →L[ℝ] (Fin q → ℝ)) x :=
    hasFDerivAt_const (M *ᵥ v) x
  rw [h0.fderiv]; rfl

private noncomputable def mulVecProjCLM {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) (i : Fin p) :
    (Fin q → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun dw ↦ (M *ᵥ dw) i
      map_add' := fun d₁ d₂ ↦ by simp [mulVec_add]
      map_smul' := fun (r : ℝ) d ↦ by simp [mulVec_smul] }

private lemma hasFDerivAt_bilinDotMulVec {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    (x : Fin p → ℝ) (u : Fin q → ℝ) :
    HasFDerivAt (fun w : (Fin p → ℝ) × (Fin q → ℝ) ↦ w.1 ⬝ᵥ (M *ᵥ w.2))
      (LinearMap.toContinuousLinearMap
        { toFun := fun dw ↦ x ⬝ᵥ (M *ᵥ dw.2) + dw.1 ⬝ᵥ (M *ᵥ u)
          map_add' := fun d₁ d₂ ↦ by
            simp only [Prod.snd_add, Prod.fst_add, mulVec_add, dotProduct_add, add_dotProduct]
            ring
          map_smul' := fun (r : ℝ) d ↦ by
            simp only [Prod.smul_snd, Prod.smul_fst, mulVec_smul, dotProduct_smul, smul_dotProduct,
              RingHom.id_apply, smul_eq_mul]
            ring }) (x, u) := by
  have hproj : ∀ i : Fin p, HasFDerivAt (fun w : (Fin p → ℝ) × (Fin q → ℝ) ↦ w.1 i)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) i).comp
        (ContinuousLinearMap.fst ℝ (Fin p → ℝ) (Fin q → ℝ))) (x, u) := fun i ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) i).comp
      (ContinuousLinearMap.fst ℝ (Fin p → ℝ) (Fin q → ℝ))).hasFDerivAt
  have hmv : ∀ i : Fin p, HasFDerivAt (fun w : (Fin p → ℝ) × (Fin q → ℝ) ↦ (M *ᵥ w.2) i)
      ((mulVecProjCLM M i).comp (ContinuousLinearMap.snd ℝ (Fin p → ℝ) (Fin q → ℝ)))
      (x, u) := fun i ↦
    (mulVecProjCLM M i).hasFDerivAt.comp (x, u) hasFDerivAt_snd
  have hsum : HasFDerivAt
      (fun w : (Fin p → ℝ) × (Fin q → ℝ) ↦ ∑ i : Fin p, w.1 i * (M *ᵥ w.2) i)
      (∑ i : Fin p, (x i • ((mulVecProjCLM M i).comp
          (ContinuousLinearMap.snd ℝ (Fin p → ℝ) (Fin q → ℝ))) +
        (M *ᵥ u) i • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) i).comp
          (ContinuousLinearMap.fst ℝ (Fin p → ℝ) (Fin q → ℝ))))) (x, u) :=
    HasFDerivAt.fun_sum fun i _ ↦ (hproj i).mul (hmv i)
  refine hsum.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro dw
  rw [FunLike.coe_sum, Finset.sum_apply]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    mulVecProjCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    smul_eq_mul]
  change (∑ i : Fin p, (x i * (M *ᵥ dw.2) i + (M *ᵥ u) i * dw.1 i)) =
    x ⬝ᵥ (M *ᵥ dw.2) + dw.1 ⬝ᵥ (M *ᵥ u)
  rw [Finset.sum_add_distrib]
  simp only [dotProduct]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma hasFDerivAt_quad_linear_const {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) (hM : M.IsSymm)
    (b : Fin p → ℝ) (c : ℝ) (x : Fin p → ℝ) :
    HasFDerivAt (fun z ↦ (1 / 2 : ℝ) * (z ⬝ᵥ (M *ᵥ z)) + b ⬝ᵥ z + c)
      (LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ (M *ᵥ x + b) ⬝ᵥ v
          map_add' := fun u v ↦ by simp [dotProduct_add]
          map_smul' := fun (r : ℝ) v ↦ by simp [dotProduct_smul] }) x := by
  have hid : HasFDerivAt (fun z : Fin p → ℝ ↦ z) (ContinuousLinearMap.id ℝ (Fin p → ℝ)) x :=
    hasFDerivAt_id x
  have hq := ((hasFDerivAt_bilinDotMulVec M x x).comp (f := fun z ↦ (z, z)) x
    (hid.prodMk hid)).const_mul (1 / 2 : ℝ)
  let Llin : (Fin p → ℝ) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ b ⬝ᵥ v
        map_add' := fun u v ↦ by simp [dotProduct_add]
        map_smul' := fun (r : ℝ) v ↦ by simp [dotProduct_smul] }
  refine ((hq.add Llin.hasFDerivAt).add_const c).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  change (1 / 2 : ℝ) * (x ⬝ᵥ (M *ᵥ v) + v ⬝ᵥ (M *ᵥ x)) + b ⬝ᵥ v = (M *ᵥ x + b) ⬝ᵥ v
  rw [dotProduct_mulVec, ← mulVec_transpose, hM.eq, dotProduct_comm v (M *ᵥ x), add_dotProduct]
  ring

private lemma vecGrad_quad_linear_const {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) (hM : M.IsSymm)
    (b : Fin p → ℝ) (c : ℝ) (x : Fin p → ℝ) :
    vecGrad (fun z ↦ (1 / 2 : ℝ) * (z ⬝ᵥ (M *ᵥ z)) + b ⬝ᵥ z + c) x = M *ᵥ x + b := by
  ext i; rw [vecGrad_def]
  rw [(hasFDerivAt_quad_linear_const M hM b c x).fderiv]
  simp [dotProduct, Pi.single_apply]

private lemma selfHess_quad_linear_const {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) (hM : M.IsSymm)
    (b : Fin p → ℝ) (c : ℝ) (x : Fin p → ℝ) :
    selfHess (fun z ↦ (1 / 2 : ℝ) * (z ⬝ᵥ (M *ᵥ z)) + b ⬝ᵥ z + c) x = M := by
  ext a b'
  rw [selfHess_def]; dsimp only [Matrix.of_apply]
  have hgrad : ∀ z : Fin p → ℝ,
      fderiv ℝ (fun w ↦ (1 / 2 : ℝ) * (w ⬝ᵥ (M *ᵥ w)) + b ⬝ᵥ w + c) z (Pi.single b' 1) =
        (M *ᵥ z + b) b' := fun z ↦ by
    rw [(hasFDerivAt_quad_linear_const M hM b c z).fderiv]; simp [dotProduct, Pi.single_apply]
  simp_rw [hgrad]
  let Lrow : (Fin p → ℝ) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ (M *ᵥ v) b'
        map_add' := fun u v ↦ by simp [mulVec_add]
        map_smul' := fun r v ↦ by simp [mulVec_smul] }
  have hd : HasFDerivAt (fun z ↦ (M *ᵥ z + b) b') Lrow x := by
    simpa [Lrow] using Lrow.hasFDerivAt.add_const (b b')
  rw [hd.fderiv]
  simp [Lrow, Matrix.mulVec, dotProduct, Pi.single_apply, hM.apply a b']

private lemma crossHess_bilinear_quad {p q : ℕ} (Lxx : Matrix (Fin p) (Fin p) ℝ)
    (Lxu : Matrix (Fin p) (Fin q) ℝ) (Luu : Matrix (Fin q) (Fin q) ℝ)
    (lx : Fin p → ℝ) (lu : Fin q → ℝ) (cℓ : ℝ) (x : Fin p → ℝ) (u : Fin q → ℝ) :
    crossHess (fun z v ↦ (1 / 2 : ℝ) * (z ⬝ᵥ (Lxx *ᵥ z)) + z ⬝ᵥ (Lxu *ᵥ v) +
        (1 / 2 : ℝ) * (v ⬝ᵥ (Luu *ᵥ v)) + lx ⬝ᵥ z + lu ⬝ᵥ v + cℓ) x u = Lxu := by
  ext a b
  rw [crossHess_def]; dsimp only [Matrix.of_apply]
  have hinner : ∀ y : Fin p → ℝ,
      fderiv ℝ (fun v ↦ (1 / 2 : ℝ) * (y ⬝ᵥ (Lxx *ᵥ y)) + y ⬝ᵥ (Lxu *ᵥ v) +
        (1 / 2 : ℝ) * (v ⬝ᵥ (Luu *ᵥ v)) + lx ⬝ᵥ y + lu ⬝ᵥ v + cℓ) u (Pi.single b 1) =
        ((Lxu *ᵥ Pi.single b 1) ⬝ᵥ y) +
          ((1 / 2 : ℝ) * ((Pi.single b 1) ⬝ᵥ (Luu *ᵥ u) + u ⬝ᵥ (Luu *ᵥ Pi.single b 1)) +
            lu ⬝ᵥ Pi.single b 1) := by
    intro y
    let Lv : (Fin q → ℝ) →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun dv ↦ y ⬝ᵥ (Lxu *ᵥ dv) +
            (1 / 2 : ℝ) * (u ⬝ᵥ (Luu *ᵥ dv) + dv ⬝ᵥ (Luu *ᵥ u)) + lu ⬝ᵥ dv
          map_add' := fun d₁ d₂ ↦ by
            simp only [mulVec_add, dotProduct_add, add_dotProduct]; ring
          map_smul' := fun r d ↦ by
            simp only [RingHom.id_apply, mulVec_smul, dotProduct_smul, smul_dotProduct,
              smul_eq_mul]; ring }
    have hid : HasFDerivAt (fun v : Fin q → ℝ ↦ v) (ContinuousLinearMap.id ℝ (Fin q → ℝ)) u :=
      hasFDerivAt_id u
    have hq := ((hasFDerivAt_bilinDotMulVec Luu u u).comp (f := fun z ↦ (z, z)) u
      (hid.prodMk hid)).const_mul (1 / 2 : ℝ)
    let L1 : (Fin q → ℝ) →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun dv ↦ y ⬝ᵥ (Lxu *ᵥ dv)
          map_add' := fun d₁ d₂ ↦ by simp [mulVec_add, dotProduct_add]
          map_smul' := fun r d ↦ by simp [mulVec_smul, dotProduct_smul] }
    let L2 : (Fin q → ℝ) →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun dv ↦ lu ⬝ᵥ dv
          map_add' := fun d₁ d₂ ↦ by simp [dotProduct_add]
          map_smul' := fun r d ↦ by simp [dotProduct_smul] }
    have hd : HasFDerivAt (fun v ↦ (1 / 2 : ℝ) * (y ⬝ᵥ (Lxx *ᵥ y)) + y ⬝ᵥ (Lxu *ᵥ v) +
        (1 / 2 : ℝ) * (v ⬝ᵥ (Luu *ᵥ v)) + lx ⬝ᵥ y + lu ⬝ᵥ v + cℓ) Lv u := by
      refine (((((hasFDerivAt_const ((1 / 2 : ℝ) * (y ⬝ᵥ (Lxx *ᵥ y))) u).add
        L1.hasFDerivAt).add hq).add
        (hasFDerivAt_const (lx ⬝ᵥ y) u)).add L2.hasFDerivAt |>.add_const cℓ).congr_fderiv ?_
      apply ContinuousLinearMap.ext
      intro dv
      change (0 + y ⬝ᵥ (Lxu *ᵥ dv) +
        (1 / 2 : ℝ) * (u ⬝ᵥ (Luu *ᵥ dv) + dv ⬝ᵥ (Luu *ᵥ u)) + 0 + lu ⬝ᵥ dv) =
        y ⬝ᵥ (Lxu *ᵥ dv) + (1 / 2 : ℝ) * (u ⬝ᵥ (Luu *ᵥ dv) + dv ⬝ᵥ (Luu *ᵥ u)) + lu ⬝ᵥ dv
      ring
    rw [hd.fderiv]
    simp only [Lv, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
    rw [dotProduct_comm y (Lxu *ᵥ Pi.single b 1)]
    ring
  simp_rw [hinner]
  let Ly : (Fin p → ℝ) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun dy ↦ (Lxu *ᵥ Pi.single b 1) ⬝ᵥ dy
        map_add' := fun d₁ d₂ ↦ by simp [dotProduct_add]
        map_smul' := fun r d ↦ by simp [dotProduct_smul] }
  have hdy : HasFDerivAt (fun y ↦ (Lxu *ᵥ Pi.single b 1) ⬝ᵥ y +
      ((1 / 2 : ℝ) * ((Pi.single b 1) ⬝ᵥ (Luu *ᵥ u) + u ⬝ᵥ (Luu *ᵥ Pi.single b 1)) +
        lu ⬝ᵥ Pi.single b 1)) Ly x :=
    Ly.hasFDerivAt.add_const _
  rw [hdy.fderiv]
  simp [Ly, Matrix.mulVec, dotProduct, Pi.single_apply]

end AffineQuadraticHelpers

/-- **Linear-Quadratic One-Step Exactness (`method.tex:172`)**:
When the dynamics `f_k` and observations `h_k` are affine and the stage and terminal costs
`ℓ_k, ℓ_T` are symmetric quadratic (`AffineQuadraticGame`), a single step of Algorithm 1
from any nonsingular nominal trajectory `z` reaches an exact stationary point `z + p` of
`trajObjective` (`IsStationaryPoint ... (z + stagewiseNewtonStep ... z)`). -/
theorem isStationaryPoint_add_stagewiseNewtonStep_of_affineQuadratic {T t nx ny nu : ℕ}
    (ht : t ≤ T) (μ : ℝ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (ℓT : (Fin nx → ℝ) → ℝ)
    (xHat0 : Fin nx → ℝ) (uPast : ℕ → (Fin nu → ℝ)) (yMeas : ℕ → (Fin ny → ℝ))
    (P : Matrix (Fin nx) (Fin nx) ℝ) (hPsymm : P.IsSymm)
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (hQsymm : ∀ j < T, (Q (j + 1)).IsSymm)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ) (hRsymm : ∀ j ∈ Finset.Icc 1 t, (R j).IsSymm)
    (hlq : AffineQuadraticGame T t nx ny nu f h ℓ ℓT)
    (z : TrajectoryVec T t nx nu)
    (hns : StagewiseNonsingular T t μ f h ℓ ℓT xHat0 yMeas P Q R
      (fun k ↦ if hk : k < T + 1 then unpackState z ⟨k, hk⟩ else 0)
      (combineControl t uPast
        (fun j ↦ if hj : j - t < T - t then unpackControl z ⟨j - t, hj⟩ else 0))) :
    IsStationaryPoint T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R
      (z + stagewiseNewtonStep T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R z) := by
  set p := stagewiseNewtonStep T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R z
  set x : ℕ → (Fin nx → ℝ) := fun k ↦ if hk : k < T + 1 then unpackState z ⟨k, hk⟩ else 0
  set u : ℕ → (Fin nu → ℝ) := combineControl t uPast
    (fun j ↦ if hj : j - t < T - t then unpackControl z ⟨j - t, hj⟩ else 0)
  set px : ℕ → (Fin nx → ℝ) := fun k ↦ if hk : k < T + 1 then unpackState p ⟨k, hk⟩ else 0
  set pu : ℕ → (Fin nu → ℝ) := fun j ↦
    if hj : j - t < T - t then unpackControl p ⟨j - t, hj⟩ else 0
  set x' : ℕ → (Fin nx → ℝ) := fun k ↦ if hk : k < T + 1 then unpackState (z + p) ⟨k, hk⟩ else 0
  set u' : ℕ → (Fin nu → ℝ) := combineControl t uPast
    (fun j ↦ if hj : j - t < T - t then unpackControl (z + p) ⟨j - t, hj⟩ else 0)
  have hx'_eq : ∀ k ≤ T, x' k = x k + px k := by
    intro k hkT
    simp only [x', x, px, dite_eq_left (Nat.lt_succ_of_le hkT)]
    ext i; rfl
  have hu'_eq : ∀ k < T, u' k = u k + (if t ≤ k then pu k else 0) := by
    intro k hkT
    by_cases htk : t ≤ k
    · simp only [u', u, pu, combineControl_of_le htk, dite_eq_left (show k - t < T - t by omega),
        htk, ite_true]
      ext i; rfl
    · simp [u', u, combineControl_of_lt (Nat.lt_of_not_le htk), htk]
  have hnewt := stagewiseNewtonStep_satisfies_newtonLinearSystem ht μ f h ℓ ℓT xHat0 uPast yMeas
    P Q R z hns
  dsimp only at hnewt
  have hdynX : ∀ k < T, ∀ y v, dynJacX f y v k = hlq.A k := by
    intro k hkT y v
    have hfun : (fun z' ↦ f k z' (v k)) = fun z' ↦ hlq.A k *ᵥ z' + (hlq.B k *ᵥ v k + hlq.c k) := by
      ext1 z'; rw [hlq.hf k hkT]; abel
    rw [dynJacX_def]; rw [hfun, vecJac_mulVec_add_const]
  have hdynU : ∀ k < T, ∀ y v, dynJacU f y v k = hlq.B k := by
    intro k hkT y v
    have hfun : (fun w' ↦ f k (y k) w') = fun w' ↦ hlq.B k *ᵥ w' + (hlq.A k *ᵥ y k + hlq.c k) := by
      ext1 w'; rw [hlq.hf k hkT]; abel
    rw [dynJacU_def]; rw [hfun, vecJac_mulVec_add_const]
  have hmeasX : ∀ k ∈ Finset.Icc 1 t, ∀ y, measJacX h y k = hlq.H k := by
    intro k hk y
    rw [measJacX_def]
    rw [show h k = fun z' ↦ hlq.H k *ᵥ z' + hlq.d k from funext (hlq.hh k hk),
      vecJac_mulVec_add_const]
  have hcostGX : ∀ k < T, ∀ y v,
      costGradX ℓ y v k = hlq.Lxx k *ᵥ y k + hlq.Lxu k *ᵥ v k + hlq.lx k := by
    intro k hkT y v
    have hfun : (fun z' ↦ ℓ k z' (v k)) = fun z' ↦
        (1 / 2 : ℝ) * (z' ⬝ᵥ (hlq.Lxx k *ᵥ z')) + (hlq.Lxu k *ᵥ v k + hlq.lx k) ⬝ᵥ z' +
          ((1 / 2 : ℝ) * (v k ⬝ᵥ (hlq.Luu k *ᵥ v k)) + hlq.lu k ⬝ᵥ v k + hlq.cℓ k) := by
      ext z'
      rw [hlq.hℓ k hkT, add_dotProduct, dotProduct_comm z' (hlq.Lxu k *ᵥ v k),
        dotProduct_comm (hlq.lx k) z']
      ring
    rw [costGradX_def]; rw [hfun, vecGrad_quad_linear_const (hlq.Lxx k) (hlq.hLxx_symm k hkT)]; abel
  have hcostGU : ∀ k < T, ∀ y v,
      costGradU ℓ y v k = (hlq.Lxu k)ᵀ *ᵥ y k + hlq.Luu k *ᵥ v k + hlq.lu k := by
    intro k hkT y v
    have hfun : (fun w' ↦ ℓ k (y k) w') = fun w' ↦
        (1 / 2 : ℝ) * (w' ⬝ᵥ (hlq.Luu k *ᵥ w')) + ((hlq.Lxu k)ᵀ *ᵥ y k + hlq.lu k) ⬝ᵥ w' +
          ((1 / 2 : ℝ) * (y k ⬝ᵥ (hlq.Lxx k *ᵥ y k)) + hlq.lx k ⬝ᵥ y k + hlq.cℓ k) := by
      ext w'
      have hcross : ((hlq.Lxu k)ᵀ *ᵥ y k) ⬝ᵥ w' = y k ⬝ᵥ (hlq.Lxu k *ᵥ w') := by
        simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Finset.sum_mul,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hlq.hℓ k hkT, add_dotProduct, hcross, dotProduct_comm (hlq.lu k) w']
      ring
    rw [costGradU_def]; rw [hfun, vecGrad_quad_linear_const (hlq.Luu k) (hlq.hLuu_symm k hkT)]; abel
  have htermGX : ∀ yT, termGradX ℓT yT = hlq.LxxT *ᵥ yT + hlq.lxT := fun yT ↦ by
    rw [termGradX_def]
    convert vecGrad_quad_linear_const hlq.LxxT hlq.hLxxT_symm hlq.lxT hlq.cℓT yT using 2
    exact funext hlq.hℓT
  have haugXX : ∀ k < T, augCostHessXX t μ f h ℓ yMeas Q R x u k = hlq.Lxx k := by
    intro k hkT
    rw [augCostHessXX_def]
    have hfun_l : (fun z' ↦ ℓ k z' (u k)) = fun z' ↦
        (1 / 2 : ℝ) * (z' ⬝ᵥ (hlq.Lxx k *ᵥ z')) + (hlq.Lxu k *ᵥ u k + hlq.lx k) ⬝ᵥ z' +
          ((1 / 2 : ℝ) * (u k ⬝ᵥ (hlq.Luu k *ᵥ u k)) + hlq.lu k ⬝ᵥ u k + hlq.cℓ k) := by
      ext z'
      rw [hlq.hℓ k hkT, add_dotProduct, dotProduct_comm z' (hlq.Lxu k *ᵥ u k),
        dotProduct_comm (hlq.lx k) z']
      ring
    have hfun_f : (fun z' ↦ f k z' (u k)) =
        fun z' ↦ hlq.A k *ᵥ z' + (hlq.B k *ᵥ u k + hlq.c k) := by
      ext1 z'; rw [hlq.hf k hkT]; abel
    have hf0 : (Matrix.of fun a b ↦ μ⁻¹ * (stateDefect f x u k ⬝ᵥ ((Q (k + 1))⁻¹ *ᵥ
        fderiv ℝ (fun z₁ ↦ fderiv ℝ (fun z₂ ↦ f k z₂ (u k)) z₁ (Pi.single b 1)) (x k)
          (Pi.single a 1)))) = 0 := by
      ext a b; dsimp only [Matrix.of_apply]; rw [hfun_f, vecSecondDeriv_mulVec_add_const]; simp
    rw [hfun_l, selfHess_quad_linear_const (hlq.Lxx k) (hlq.hLxx_symm k hkT), hf0, add_zero]
    split_ifs with hm
    · have hh0 : (Matrix.of fun a b ↦ μ⁻¹ * (measDefect h yMeas x k ⬝ᵥ ((R k)⁻¹ *ᵥ
          fderiv ℝ (fun z₁ ↦ fderiv ℝ (h k) z₁ (Pi.single b 1)) (x k) (Pi.single a 1)))) = 0 := by
        ext a b
        dsimp only [Matrix.of_apply]
        rw [show h k = fun z' ↦ hlq.H k *ᵥ z' + hlq.d k from
              funext (hlq.hh k (Finset.mem_Icc.mpr hm)),
          vecSecondDeriv_mulVec_add_const]
        simp
      rw [hh0, add_zero]
    · exact add_zero _
  have haugXU : ∀ k < T, augCostHessXU μ f ℓ Q x u k = hlq.Lxu k := by
    intro k hkT
    rw [augCostHessXU_def]
    have hf0 : (Matrix.of fun a b ↦ μ⁻¹ * (stateDefect f x u k ⬝ᵥ
        ((Q (k + 1))⁻¹ *ᵥ vecTensor2 (f k) (x k) (u k) a b))) = 0 := by
      ext a b; dsimp only [Matrix.of_apply]; rw [vecTensor2_def]
      have h1 : ∀ z₁, fderiv ℝ (fun z₂ ↦ f k z₁ z₂) (u k) (Pi.single b 1) =
          hlq.B k *ᵥ Pi.single b 1 := fun z₁ ↦ by
        have hfun_u : (fun z₂ ↦ f k z₁ z₂) =
            fun z₂ ↦ hlq.B k *ᵥ z₂ + (hlq.A k *ᵥ z₁ + hlq.c k) := by
          ext1 z₂; rw [hlq.hf k hkT z₁ z₂]; abel
        rw [hfun_u, (hasFDerivAt_mulVec_add_const _ _ _).fderiv]; rfl
      simp_rw [h1]; simp
    rw [show ℓ k = fun z' v' ↦ (1 / 2 : ℝ) * (z' ⬝ᵥ (hlq.Lxx k *ᵥ z')) + z' ⬝ᵥ (hlq.Lxu k *ᵥ v') +
      (1 / 2 : ℝ) * (v' ⬝ᵥ (hlq.Luu k *ᵥ v')) + hlq.lx k ⬝ᵥ z' + hlq.lu k ⬝ᵥ v' + hlq.cℓ k from
      by ext z' v'; exact hlq.hℓ k hkT z' v', crossHess_bilinear_quad, hf0, add_zero]
  have haugUU : ∀ k < T, augCostHessUU μ f ℓ Q x u k = hlq.Luu k := by
    intro k hkT
    rw [augCostHessUU_def]
    have hfun_l : (fun w' ↦ ℓ k (x k) w') = fun w' ↦
        (1 / 2 : ℝ) * (w' ⬝ᵥ (hlq.Luu k *ᵥ w')) + ((hlq.Lxu k)ᵀ *ᵥ x k + hlq.lu k) ⬝ᵥ w' +
          ((1 / 2 : ℝ) * (x k ⬝ᵥ (hlq.Lxx k *ᵥ x k)) + hlq.lx k ⬝ᵥ x k + hlq.cℓ k) := by
      ext w'
      have hcross : ((hlq.Lxu k)ᵀ *ᵥ x k) ⬝ᵥ w' = x k ⬝ᵥ (hlq.Lxu k *ᵥ w') := by
        simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Finset.sum_mul,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hlq.hℓ k hkT (x k) w', add_dotProduct, hcross, dotProduct_comm (hlq.lu k) w']
      ring
    have hfun_f : (fun w' ↦ f k (x k) w') =
        fun w' ↦ hlq.B k *ᵥ w' + (hlq.A k *ᵥ x k + hlq.c k) := by
      ext1 w'; rw [hlq.hf k hkT (x k) w']; abel
    have hf0 : (Matrix.of fun a b ↦ μ⁻¹ * (stateDefect f x u k ⬝ᵥ ((Q (k + 1))⁻¹ *ᵥ
        fderiv ℝ (fun v₁ ↦ fderiv ℝ (fun v₂ ↦ f k (x k) v₂) v₁ (Pi.single b 1)) (u k)
          (Pi.single a 1)))) = 0 := by
      ext a b; dsimp; rw [hfun_f, vecSecondDeriv_mulVec_add_const]; simp
    rw [hfun_l, selfHess_quad_linear_const (hlq.Luu k) (hlq.hLuu_symm k hkT), hf0, add_zero]
  have htermAug : termHessXXAug T t μ h ℓT yMeas R (x T) = hlq.LxxT := by
    have hquad : termHessXX ℓT (x T) = hlq.LxxT := by
      rw [termHessXX_def]
      convert selfHess_quad_linear_const hlq.LxxT hlq.hLxxT_symm hlq.lxT hlq.cℓT (x T) using 2
      exact funext hlq.hℓT
    by_cases hT1 : 1 ≤ T
    · rw [termHessXXAug_eq_termHessXX μ h ℓT yMeas R (x T) ?_, hquad]
      by_cases htT : t < T
      · exact Or.inl htT
      · right; intro a b
        have hmem : T ∈ Finset.Icc 1 t := Finset.mem_Icc.mpr ⟨hT1, by omega⟩
        rw [show h T = fun z' ↦ hlq.H T *ᵥ z' + hlq.d T from funext (hlq.hh T hmem),
          vecSecondDeriv_mulVec_add_const]
    · rw [termHessXXAug_def]; simp [hT1, hquad]
  have hw_lin : ∀ k < T,
      stateDefect f x' u' k = stateDefect f x u k -
        (dynJacX f x u k *ᵥ px k +
          (if t ≤ k then dynJacU f x u k *ᵥ pu k else 0) - px (k + 1)) := by
    intro k hkT
    rw [stateDefect_def, stateDefect_def]
    rw [hx'_eq (k + 1) (by omega), hx'_eq k (by omega), hu'_eq k hkT,
      hlq.hf k hkT, hlq.hf k hkT, hdynX k hkT, hdynU k hkT]
    simp only [mulVec_add]
    split_ifs <;> try simp only [mulVec_zero, add_zero]
    all_goals abel
  have hgradX_zero : ∀ k ≤ T,
      blockGradX T t μ f h ℓ ℓT xHat0 yMeas P Q R x' u' k = 0 := by
    intro k hkT
    have hlin : blockGradX T t μ f h ℓ ℓT xHat0 yMeas P Q R x' u' k =
        blockGradX T t μ f h ℓ ℓT xHat0 yMeas P Q R x u k +
          blockHessActionX T t μ f h ℓ ℓT yMeas P Q R x u px pu k := by
      rw [blockGradX_def, blockHessActionX_def]
      have hprev :
          -(μ⁻¹ • (if k = 0 then P⁻¹ *ᵥ (x' 0 - xHat0)
              else (Q k)⁻¹ *ᵥ (x' k - f (k - 1) (x' (k - 1)) (u' (k - 1))))) =
          -(μ⁻¹ • (if k = 0 then P⁻¹ *ᵥ (x 0 - xHat0)
              else (Q k)⁻¹ *ᵥ (x k - f (k - 1) (x (k - 1)) (u (k - 1))))) +
            (if k = 0 then -μ⁻¹ • (P⁻¹ *ᵥ px 0)
              else μ⁻¹ • ((Q k)⁻¹ *ᵥ (dynJacX f x u (k - 1) *ᵥ px (k - 1) +
                (if t ≤ k - 1 then dynJacU f x u (k - 1) *ᵥ pu (k - 1) else 0) - px k))) := by
        by_cases hk0 : k = 0
        · subst hk0
          simp only [ite_true, hx'_eq 0 (Nat.zero_le T)]
          rw [show x 0 + px 0 - xHat0 = (x 0 - xHat0) + px 0 by abel,
            mulVec_add, smul_add, neg_add, neg_smul]
        · simp only [hk0, ite_false]
          have hdiff1 : x' k - f (k - 1) (x' (k - 1)) (u' (k - 1)) =
              (x k - f (k - 1) (x (k - 1)) (u (k - 1))) -
                (dynJacX f x u (k - 1) *ᵥ px (k - 1) +
                  (if t ≤ k - 1 then dynJacU f x u (k - 1) *ᵥ pu (k - 1) else 0) - px k) := by
            have := hw_lin (k - 1) (by omega)
            rw [stateDefect_def, stateDefect_def] at this
            rwa [show k - 1 + 1 = k by omega] at this
          rw [hdiff1, mulVec_sub, smul_sub]
          abel
      have hmeas :
          μ⁻¹ • (if 1 ≤ k ∧ k ≤ t then
              (measJacX h x' k)ᵀ *ᵥ ((R k)⁻¹ *ᵥ measDefect h yMeas x' k) else 0) =
          μ⁻¹ • (if 1 ≤ k ∧ k ≤ t then
              (measJacX h x k)ᵀ *ᵥ ((R k)⁻¹ *ᵥ measDefect h yMeas x k) else 0) +
            (if 1 ≤ k ∧ k ≤ t then
              -μ⁻¹ • ((measJacX h x k)ᵀ *ᵥ ((R k)⁻¹ *ᵥ (measJacX h x k *ᵥ px k)))
            else 0) := by
        by_cases hm : 1 ≤ k ∧ k ≤ t
        · have hmem : k ∈ Finset.Icc 1 t := Finset.mem_Icc.mpr hm
          simp only [hm, and_self, ite_true, hmeasX k hmem]
          have hγ : measDefect h yMeas x' k = measDefect h yMeas x k - hlq.H k *ᵥ px k := by
            rw [measDefect_def, measDefect_def]
            rw [hx'_eq k hkT, hlq.hh k hmem, hlq.hh k hmem, mulVec_add]
            abel
          rw [hγ, mulVec_sub, mulVec_sub, smul_sub, neg_smul, sub_eq_add_neg]
        · simp [hm]
      rw [blockGradX_def]
      rcases eq_or_ne k T with hkT_eq | hkT'
      · have hprevT := hkT_eq ▸ hprev
        have hmeasT := hkT_eq ▸ hmeas
        rw [hkT_eq]
        simp only [ite_true]
        rw [sub_eq_add_neg (termGradX ℓT (x' T)), hprevT, hmeasT, htermGX, htermGX,
          hx'_eq T (le_refl T), htermAug, mulVec_add]
        abel
      · have hklt : k < T := by omega
        simp only [hkT', ite_false]
        rw [sub_eq_add_neg (costGradX ℓ x' u' k + _), hprev, hmeas]
        simp only [hcostGX k hklt, hx'_eq k hkT, hu'_eq k hklt, haugXX k hklt, haugXU k hklt,
          hdynX k hklt, hdynU k hklt, hw_lin k hklt]
        by_cases htk : t ≤ k
        · simp only [htk, ite_true, mulVec_add, mulVec_sub, smul_add, smul_sub]
          abel
        · simp only [htk, ite_false, add_zero, mulVec_add, mulVec_sub, smul_add, smul_sub]
          abel
    rw [hlin, hnewt.1 k hkT, add_neg_cancel]
  have hgradU_zero : ∀ k, t ≤ k → k < T → blockGradU μ f ℓ Q x' u' k = 0 := by
    intro k htk hkT
    have hlin : blockGradU μ f ℓ Q x' u' k =
        blockGradU μ f ℓ Q x u k + blockHessActionU μ f ℓ Q x u px pu k := by
      rw [blockGradU_def, blockGradU_def, blockHessActionU_def, augCostHessUX_def]
      simp only [hcostGU k hkT, hx'_eq k (by omega), hu'_eq k hkT,
        haugXU k hkT, haugUU k hkT, hdynX k hkT, hdynU k hkT, hw_lin k hkT,
        htk, ite_true, mulVec_add, mulVec_sub, smul_add, smul_sub]
      abel
    rw [hlin, hnewt.2 k htk hkT, add_neg_cancel]
  have hfst : ∀ j, HasFDerivAt (fun q : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ q.1)
      (ContinuousLinearMap.fst ℝ (Fin nx → ℝ) (Fin nu → ℝ)) (x' j, u' j) :=
    fun _ ↦ hasFDerivAt_fst
  have hsnd : ∀ j, HasFDerivAt (fun q : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ q.2)
      (ContinuousLinearMap.snd ℝ (Fin nx → ℝ) (Fin nu → ℝ)) (x' j, u' j) :=
    fun _ ↦ hasFDerivAt_snd
  have hdiff_f : ∀ j < T, DifferentiableAt ℝ
      (fun q : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ f j q.1 q.2) (x' j, u' j) := fun j hjT ↦ by
    rw [show (fun q : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ f j q.1 q.2) =
      fun q ↦ hlq.A j *ᵥ q.1 + hlq.B j *ᵥ q.2 + hlq.c j from by ext1 q; exact hlq.hf j hjT q.1 q.2]
    convert (((hasFDerivAt_mulVec_add_const (hlq.A j) 0 (x' j)).comp (x' j, u' j)
      (hfst j)).differentiableAt.add
      (((hasFDerivAt_mulVec_add_const (hlq.B j) 0 (u' j)).comp (x' j, u' j)
        (hsnd j)).differentiableAt)).add_const (hlq.c j) using 1
    ext q; simp
  have hdiff_h : ∀ j ∈ Finset.Icc 1 t, DifferentiableAt ℝ (h j) (x' j) := fun j hj ↦ by
    rw [show h j = fun z' ↦ hlq.H j *ᵥ z' + hlq.d j from funext (hlq.hh j hj)]
    exact (hasFDerivAt_mulVec_add_const (hlq.H j) (hlq.d j) (x' j)).differentiableAt
  have hdiff_ℓ : ∀ j < T, DifferentiableAt ℝ
      (fun q : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ ℓ j q.1 q.2) (x' j, u' j) := fun j hjT ↦ by
    rw [show (fun q : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ ℓ j q.1 q.2) =
      fun q ↦ (1 / 2 : ℝ) * (q.1 ⬝ᵥ (hlq.Lxx j *ᵥ q.1)) + q.1 ⬝ᵥ (hlq.Lxu j *ᵥ q.2) +
        (1 / 2 : ℝ) * (q.2 ⬝ᵥ (hlq.Luu j *ᵥ q.2)) + hlq.lx j ⬝ᵥ q.1 + hlq.lu j ⬝ᵥ q.2 + hlq.cℓ j
      from by ext1 q; exact hlq.hℓ j hjT q.1 q.2]
    have h1 := ((hasFDerivAt_quad_linear_const (hlq.Lxx j) (hlq.hLxx_symm j hjT) (hlq.lx j) 0
      (x' j)).comp (x' j, u' j) (hfst j)).differentiableAt
    have h2 := ((hasFDerivAt_quad_linear_const (hlq.Luu j) (hlq.hLuu_symm j hjT) (hlq.lu j)
      (hlq.cℓ j) (u' j)).comp (x' j, u' j) (hsnd j)).differentiableAt
    have h3 : DifferentiableAt ℝ (fun q : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ q.1 ⬝ᵥ (hlq.Lxu j *ᵥ q.2))
        (x' j, u' j) :=
      (hasFDerivAt_bilinDotMulVec (hlq.Lxu j) (x' j) (u' j)).differentiableAt
    convert (h1.add h2).add h3 using 1
    ext q; simp; ring
  have hdiff_ℓT : DifferentiableAt ℝ ℓT (x' T) := by
    rw [funext hlq.hℓT]
    exact (hasFDerivAt_quad_linear_const hlq.LxxT hlq.hLxxT_symm hlq.lxT hlq.cℓT
      (x' T)).differentiableAt
  have hfderiv := hasFDerivAt_trajObjective_eq_blockGrad ht μ hns.mu_ne_zero f h ℓ ℓT
    xHat0 uPast yMeas P hPsymm Q hQsymm R hRsymm (z + p) x'
    (fun k hk ↦ by dsimp [x']; rw [dite_eq_left hk])
    u' (fun j hjt ↦ by dsimp [u']; rw [combineControl_of_lt hjt])
    (fun j hjt hjT ↦ by
      dsimp [u']; rw [combineControl_of_le hjt, dite_eq_left (show j - t < T - t by omega)])
    hdiff_f hdiff_h hdiff_ℓ hdiff_ℓT
  rw [isStationaryPoint_iff]
  rw [hfderiv.fderiv]
  ext v
  simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, zero_apply]
  rw [Finset.sum_eq_zero fun k _ ↦ by
        rw [hgradX_zero k.val (Nat.lt_succ_iff.mp k.isLt), zero_dotProduct],
      Finset.sum_eq_zero fun m _ ↦ by
        rw [hgradU_zero (t + m.val) (Nat.le_add_right t m.val) (by omega), zero_dotProduct],
      add_zero]

end Papers.arxiv_2206_11341
