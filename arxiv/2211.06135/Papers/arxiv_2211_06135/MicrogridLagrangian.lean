module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Du, Shijie Zhu, Yifei Wang, Boyu Han,
   Xiaohe He, "Optimal Demand Shut-offs of AC Microgrid using AO-SBQP Method", arXiv:2211.06135,
   https://arxiv.org/abs/2211.06135. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_06135.MicrogridModel

import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Lagrangian and Analytical y-Derivatives of the AC Microgrid MPCC

Lagrangian $\mathcal{L}_0(x, u, y, \lambda_0) = E(x, u, y) - \lambda_0^\top C(x, u, y)$,
exact analytical $y$-derivatives $g = \nabla_y E$, $A = \nabla_y C$, and
$Q = \nabla_y^2 \mathcal{L}_0$, second-order Taylor exactness in $y$, and linearized physical
constraint sign analysis from Section 4.1 of Xu Du, Shijie Zhu, Yifei Wang, Boyu Han, and Xiaohe
He, *Optimal Demand Shut-offs of AC Microgrid using AO-SBQP Method* (`arXiv:2211.06135`,
`ifacconf.tex`).

## Main declarations

- **Lagrangian $\mathcal{L}_0$ and analytical $y$-derivatives**:
  - `Papers.«arxiv-2211.06135».ACMicrogrid.microgridLagrangian`,
    `Papers.«arxiv-2211.06135».ACMicrogrid.mpccObjGradY`,
    `Papers.«arxiv-2211.06135».ACMicrogrid.physConstraintJacY`,
    `Papers.«arxiv-2211.06135».ACMicrogrid.microgridHessianY`,
    `Papers.«arxiv-2211.06135».isSymm_microgridHessianY`,
    `Papers.«arxiv-2211.06135».hasFDerivAt_mpccObj_y`,
    `Papers.«arxiv-2211.06135».hasFDerivAt_physConstraintVec_y`,
    `Papers.«arxiv-2211.06135».hasFDerivAt_microgridLagrangian_y`,
    `Papers.«arxiv-2211.06135».microgridLagrangian_taylor_exact_y`,
    `Papers.«arxiv-2211.06135».isBQPFeasible_neg_jac_of_physConstraintVec_nonpos`,
    `Papers.«arxiv-2211.06135».not_isBQPFeasible_pos_jac_of_lt_bounds`.

## Source correspondence

Anchored to `ifacconf.tex` (`arXiv:2211.06135`):

- Section 4.1 (`\label{sec:LCQP}`, lines 418–448, `\label{eq:approximate}`, `\label{eq:BQP}`):
  Lagrangian $\mathcal{L}_0(x, u, y, \lambda_0)$, exact $y$-derivatives $g = \nabla_y E$,
  $A = \nabla_y C$, $Q = \nabla_y^2 \mathcal{L}_0$, exact quadratic Taylor identity in $y$, and
  linearized constraint sign consistency (`ACMicrogrid.microgridLagrangian`,
  `hasFDerivAt_mpccObj_y`, `hasFDerivAt_physConstraintVec_y`,
  `microgridLagrangian_taylor_exact_y`,
  `isBQPFeasible_neg_jac_of_physConstraintVec_nonpos`,
  `not_isBQPFeasible_pos_jac_of_lt_bounds`).
-/

@[expose] public section

open Matrix Set
open scoped BigOperators Topology

namespace Papers.arxiv_2211_06135

open Optimization Complementarity UnitCommitment

/-! ### 1. Lagrangian L_0, Analytical y-Derivatives, and Linearized Constraint Sign -/

section LagrangianAndDerivatives

variable {V : Type*}

/-- Lagrangian $\mathcal{L}_0(x, u, y, \lambda_0) = E(x, u, y) - \lambda_0^\top C(x, u, y)$
of the MPCC problem without the complementarity constraints. -/
noncomputable def ACMicrogrid.microgridLagrangian (mg : ACMicrogrid V) [Fintype V] [DecidableEq V]
    (x : ACBusState V) (u : GenInput mg.net.genBuses) (y : mg.net.demBuses → ℝ)
    (lam0 : PhysConstraintIdx V mg.net.genBuses → ℝ) : ℝ :=
  mg.mpccObj x u y - lam0 ⬝ᵥ mg.physConstraintVec x u y

lemma microgridLagrangian_def (mg : ACMicrogrid V) [Fintype V] [DecidableEq V]
    (x : ACBusState V) (u : GenInput mg.net.genBuses) (y : mg.net.demBuses → ℝ)
    (lam0 : PhysConstraintIdx V mg.net.genBuses → ℝ) :
    mg.microgridLagrangian x u y lam0 = mg.mpccObj x u y - lam0 ⬝ᵥ mg.physConstraintVec x u y :=
  rfl

/-- Analytical gradient $g = \nabla_y E(x, u, y) \in \mathbb{R}^{|\mathcal{D}|}$ of the MPCC
objective $E$ with respect to the switch vector $y$. -/
noncomputable def ACMicrogrid.mpccObjGradY (mg : ACMicrogrid V) [Fintype V] [DecidableEq V]
    (x : ACBusState V) (u : GenInput mg.net.genBuses) (k : mg.net.demBuses) : ℝ :=
  mg.rank k *
    (mg.pGenAtBus u k.1 -
      x.volt k.1 * ∑ l : V, x.volt l *
        (mg.net.condLaplacian k.1 l * Real.cos (x.angleDiff k.1 l) +
          mg.net.suscLaplacian k.1 l * Real.sin (x.angleDiff k.1 l)))

lemma mpccObjGradY_def (mg : ACMicrogrid V) [Fintype V] [DecidableEq V]
    (x : ACBusState V) (u : GenInput mg.net.genBuses) (k : mg.net.demBuses) :
    mg.mpccObjGradY x u k =
      mg.rank k *
        (mg.pGenAtBus u k.1 -
          x.volt k.1 * ∑ l : V, x.volt l *
            (mg.net.condLaplacian k.1 l * Real.cos (x.angleDiff k.1 l) +
              mg.net.suscLaplacian k.1 l * Real.sin (x.angleDiff k.1 l))) := rfl

/-- Analytical Jacobian $A = \nabla_y C(x, u, y) \in
\mathbb{R}^{(8|\mathcal{N}| + 4|\mathcal{G}|) \times |\mathcal{D}|}$ of the physical constraint
vector $C$ with respect to $y$. -/
def ACMicrogrid.physConstraintJacY (mg : ACMicrogrid V) [DecidableEq V]
    (y : mg.net.demBuses → ℝ) :
    Matrix (PhysConstraintIdx V mg.net.genBuses) mg.net.demBuses ℝ :=
  Matrix.of fun idx k ↦
    match idx with
    | Sum.inl p =>
        if p.1 = k.1 then (if p.2 = 0 then 2 * y k * mg.pDem k else 2 * y k * mg.qDem k) else 0
    | Sum.inr (Sum.inl p) =>
        if p.1 = k.1 then (if p.2 = 0 then -(2 * y k * mg.pDem k) else -(2 * y k * mg.qDem k))
        else 0
    | Sum.inr (Sum.inr _) => 0

lemma physConstraintJacY_def (mg : ACMicrogrid V) [DecidableEq V] (y : mg.net.demBuses → ℝ) :
    mg.physConstraintJacY y = Matrix.of fun idx k ↦
      match idx with
      | Sum.inl p =>
          if p.1 = k.1 then (if p.2 = 0 then 2 * y k * mg.pDem k else 2 * y k * mg.qDem k) else 0
      | Sum.inr (Sum.inl p) =>
          if p.1 = k.1 then (if p.2 = 0 then -(2 * y k * mg.pDem k) else -(2 * y k * mg.qDem k))
          else 0
      | Sum.inr (Sum.inr _) => 0 := rfl

/-- Analytical second-derivative Hessian $Q = \nabla_y^2 \mathcal{L}_0(x, u, y, \lambda_0) \in
\mathbb{R}^{|\mathcal{D}| \times |\mathcal{D}|}$ of the Lagrangian $\mathcal{L}_0$ with respect to
$y$ (a diagonal matrix). -/
def ACMicrogrid.microgridHessianY (mg : ACMicrogrid V) [DecidableEq V]
    (lam0 : PhysConstraintIdx V mg.net.genBuses → ℝ) :
    Matrix mg.net.demBuses mg.net.demBuses ℝ :=
  Matrix.of fun k l ↦
    if k = l then
      -2 * ((lam0 (Sum.inl (k.1, 0)) - lam0 (Sum.inr (Sum.inl (k.1, 0)))) * mg.pDem k +
        (lam0 (Sum.inl (k.1, 1)) - lam0 (Sum.inr (Sum.inl (k.1, 1)))) * mg.qDem k)
    else 0

lemma microgridHessianY_def (mg : ACMicrogrid V) [DecidableEq V]
    (lam0 : PhysConstraintIdx V mg.net.genBuses → ℝ) :
    mg.microgridHessianY lam0 = Matrix.of fun k l ↦
      if k = l then
        -2 * ((lam0 (Sum.inl (k.1, 0)) - lam0 (Sum.inr (Sum.inl (k.1, 0)))) * mg.pDem k +
          (lam0 (Sum.inl (k.1, 1)) - lam0 (Sum.inr (Sum.inl (k.1, 1)))) * mg.qDem k)
      else 0 := rfl

/-- The Lagrangian $y$-Hessian $Q = \nabla_y^2 \mathcal{L}_0$ is symmetric. -/
theorem isSymm_microgridHessianY (mg : ACMicrogrid V) [DecidableEq V]
    (lam0 : PhysConstraintIdx V mg.net.genBuses → ℝ) :
    (mg.microgridHessianY lam0).IsSymm := by
  ext k l
  simp only [microgridHessianY_def, Matrix.transpose_apply, Matrix.of_apply]
  by_cases hkl : k = l
  · subst hkl; rfl
  · simp [hkl, Ne.symm hkl]

variable [Fintype V] [DecidableEq V]

/-- Exact Fréchet derivative of $y \mapsto E(x, u, y)$ is `dotProductCLM (mg.mpccObjGradY x u)`. -/
theorem hasFDerivAt_mpccObj_y (mg : ACMicrogrid V)
    (x : ACBusState V) (u : GenInput mg.net.genBuses) (y : mg.net.demBuses → ℝ) :
    HasFDerivAt (fun z ↦ mg.mpccObj x u z) (dotProductCLM (mg.mpccObjGradY x u)) y := by
  have hfun : (fun z ↦ mg.mpccObj x u z) =
      fun z ↦ ∑ k : mg.net.demBuses, z k * mg.mpccObjGradY x u k := by
    ext z
    simp only [mpccObj_def, mpccObjGradY_def]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hfun]
  let π (k : mg.net.demBuses) : (mg.net.demBuses → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : mg.net.demBuses ↦ ℝ) k
  have hcoord (k : mg.net.demBuses) :
      HasFDerivAt (fun z : mg.net.demBuses → ℝ ↦ z k * mg.mpccObjGradY x u k)
        (mg.mpccObjGradY x u k • π k) y := by
    have hz : HasFDerivAt (π k) (π k) y := (π k).hasFDerivAt
    refine (hz.mul_const (mg.mpccObjGradY x u k)).congr_fderiv ?_
    ext h; simp [smul_eq_mul]
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ hcoord k
  refine hsum.congr_fderiv ?_
  ext h
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    dotProductCLM_apply, dotProduct, π, ContinuousLinearMap.proj_apply]

omit [Fintype V] in
private lemma hasFDerivAt_sq_dem (mg : ACMicrogrid V) (c : mg.net.demBuses → ℝ)
    (y : mg.net.demBuses → ℝ) (b : V) :
    HasFDerivAt (fun z : mg.net.demBuses → ℝ ↦
        if hk : b ∈ mg.net.demBuses then z ⟨b, hk⟩ ^ 2 * c ⟨b, hk⟩ else 0)
      (dotProductCLM fun k : mg.net.demBuses ↦ if b = k.1 then 2 * y k * c k else 0) y := by
  by_cases hb : b ∈ mg.net.demBuses
  · let k₀ : mg.net.demBuses := ⟨b, hb⟩
    let π : (mg.net.demBuses → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : mg.net.demBuses ↦ ℝ) k₀
    have hsq : HasFDerivAt (fun z : mg.net.demBuses → ℝ ↦ z k₀ ^ 2 * c k₀)
        ((2 * y k₀ * c k₀) • π) y := by
      have hz : HasFDerivAt π π y := π.hasFDerivAt
      have hfn2 : (fun z : mg.net.demBuses → ℝ ↦ z k₀ ^ 2 * c k₀) =
          fun z ↦ (π z * π z) * c k₀ := funext fun z ↦ by
        simp only [π, ContinuousLinearMap.proj_apply]
        ring
      rw [hfn2]
      refine ((hz.mul hz).mul_const (c k₀)).congr_fderiv ?_
      ext h
      change c k₀ * ((y k₀ • π) h + (y k₀ • π) h) = _
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, π,
        ContinuousLinearMap.proj_apply]
      ring
    have hfn : (fun z : mg.net.demBuses → ℝ ↦
        if hk : b ∈ mg.net.demBuses then z ⟨b, hk⟩ ^ 2 * c ⟨b, hk⟩ else 0) =
        fun z ↦ z k₀ ^ 2 * c k₀ := funext fun z ↦ by simp only [hb, ↓reduceDIte]; rfl
    rw [hfn]
    refine hsq.congr_fderiv ?_
    ext h
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, dotProductCLM_apply,
      dotProduct, π, ContinuousLinearMap.proj_apply]
    symm
    rw [Finset.sum_eq_single (f := fun k ↦ (if b = k.1 then 2 * y k * c k else 0) * h k) k₀
      (fun k _ hk ↦ ?_) (fun hnot ↦ (hnot (Finset.mem_univ k₀)).elim)]
    · simp [k₀]
    · have hne : b ≠ k.1 := fun heq ↦ hk (Subtype.ext heq.symm)
      simp [hne]
  · have hfn : (fun z : mg.net.demBuses → ℝ ↦
        if hk : b ∈ mg.net.demBuses then z ⟨b, hk⟩ ^ 2 * c ⟨b, hk⟩ else 0) = fun _ ↦ 0 :=
      funext fun _ ↦ by simp only [hb, ↓reduceDIte]
    rw [hfn]
    refine (hasFDerivAt_const (0 : ℝ) y).congr_fderiv ?_
    ext h
    change (0 : ℝ) = _
    simp only [dotProductCLM_apply, dotProduct]
    symm
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hne : b ≠ k.1 := fun heq ↦ hb (heq ▸ k.2)
    simp [hne]

/-- Exact Fréchet derivative of $y \mapsto C(x, u, y)_\mathrm{idx}$ is row `idx` of
`mg.physConstraintJacY y`. -/
theorem hasFDerivAt_physConstraintVec_y (mg : ACMicrogrid V)
    (x : ACBusState V) (u : GenInput mg.net.genBuses) (y : mg.net.demBuses → ℝ)
    (idx : PhysConstraintIdx V mg.net.genBuses) :
    HasFDerivAt (fun z ↦ mg.physConstraintVec x u z idx)
      (dotProductCLM fun k ↦ mg.physConstraintJacY y idx k) y := by
  rcases idx with ⟨b, i⟩ | ⟨b, i⟩ | p | p | p | p
  · rcases i with ⟨_ | _ | n, hn⟩
    · change HasFDerivAt (fun z ↦ mg.physConstraintVec x u z (Sum.inl (b, 0)))
        (dotProductCLM fun k ↦ mg.physConstraintJacY y (Sum.inl (b, 0)) k) y
      have hfn : (fun z ↦ mg.physConstraintVec x u z (Sum.inl (b, 0))) =
          fun z ↦ (mg.net.nodalActiveFlow x b - mg.pGenAtBus u b) +
            if hk : b ∈ mg.net.demBuses then z ⟨b, hk⟩ ^ 2 * mg.pDem ⟨b, hk⟩ else 0 := by
        ext z
        simp only [physConstraintVec_inl, nodalPowerFlow_apply_zero,
          netPowerSupply_apply_zero, netActiveSupply_def, pDemAtBus_def]
        ring
      rw [hfn]
      refine ((hasFDerivAt_const _ y).add (hasFDerivAt_sq_dem mg mg.pDem y b)).congr_fderiv ?_
      ext h
      simp [physConstraintJacY_def]
    · change HasFDerivAt (fun z ↦ mg.physConstraintVec x u z (Sum.inl (b, 1)))
        (dotProductCLM fun k ↦ mg.physConstraintJacY y (Sum.inl (b, 1)) k) y
      have hfn : (fun z ↦ mg.physConstraintVec x u z (Sum.inl (b, 1))) =
          fun z ↦ (mg.net.nodalReactiveFlow x b - mg.qGenAtBus u b) +
            if hk : b ∈ mg.net.demBuses then z ⟨b, hk⟩ ^ 2 * mg.qDem ⟨b, hk⟩ else 0 := by
        ext z
        simp only [physConstraintVec_inl, nodalPowerFlow_apply_one,
          netPowerSupply_apply_one, netReactiveSupply_def, qDemAtBus_def]
        ring
      rw [hfn]
      refine ((hasFDerivAt_const _ y).add (hasFDerivAt_sq_dem mg mg.qDem y b)).congr_fderiv ?_
      ext h
      simp [physConstraintJacY_def]
    · omega
  · rcases i with ⟨_ | _ | n, hn⟩
    · change HasFDerivAt (fun z ↦ mg.physConstraintVec x u z (Sum.inr (Sum.inl (b, 0))))
        (dotProductCLM fun k ↦ mg.physConstraintJacY y (Sum.inr (Sum.inl (b, 0))) k) y
      have hfn : (fun z ↦ mg.physConstraintVec x u z (Sum.inr (Sum.inl (b, 0)))) =
          fun z ↦ (mg.pGenAtBus u b - mg.net.nodalActiveFlow x b) -
            if hk : b ∈ mg.net.demBuses then z ⟨b, hk⟩ ^ 2 * mg.pDem ⟨b, hk⟩ else 0 := by
        ext z
        simp only [physConstraintVec_inr_inl, nodalPowerFlow_apply_zero,
          netPowerSupply_apply_zero, netActiveSupply_def, pDemAtBus_def]
        ring
      rw [hfn]
      refine ((hasFDerivAt_const _ y).sub (hasFDerivAt_sq_dem mg mg.pDem y b)).congr_fderiv ?_
      ext h
      change (0 : ℝ) - (dotProductCLM fun k ↦ if b = k.1 then 2 * y k * mg.pDem k else 0) h = _
      simp only [dotProductCLM_apply, dotProduct, zero_sub, ← Finset.sum_neg_distrib,
        physConstraintJacY_def, Matrix.of_apply, ↓reduceIte]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> ring
    · change HasFDerivAt (fun z ↦ mg.physConstraintVec x u z (Sum.inr (Sum.inl (b, 1))))
        (dotProductCLM fun k ↦ mg.physConstraintJacY y (Sum.inr (Sum.inl (b, 1))) k) y
      have hfn : (fun z ↦ mg.physConstraintVec x u z (Sum.inr (Sum.inl (b, 1)))) =
          fun z ↦ (mg.qGenAtBus u b - mg.net.nodalReactiveFlow x b) -
            if hk : b ∈ mg.net.demBuses then z ⟨b, hk⟩ ^ 2 * mg.qDem ⟨b, hk⟩ else 0 := by
        ext z
        simp only [physConstraintVec_inr_inl, nodalPowerFlow_apply_one,
          netPowerSupply_apply_one, netReactiveSupply_def, qDemAtBus_def]
        ring
      rw [hfn]
      refine ((hasFDerivAt_const _ y).sub (hasFDerivAt_sq_dem mg mg.qDem y b)).congr_fderiv ?_
      ext h
      change (0 : ℝ) - (dotProductCLM fun k ↦ if b = k.1 then 2 * y k * mg.qDem k else 0) h = _
      simp only [dotProductCLM_apply, dotProduct, zero_sub, ← Finset.sum_neg_distrib,
        physConstraintJacY_def, Matrix.of_apply, one_ne_zero, ↓reduceIte]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> ring
    · omega
  all_goals
    refine (hasFDerivAt_const _ y).congr_fderiv ?_
    ext h
    simp [physConstraintJacY_def]

/-- Exact Fréchet derivative of $y \mapsto \mathcal{L}_0(x, u, y, \lambda_0)$ at `y` is
$\nabla_y E(x, u, y) - (\nabla_y C(x, u, y))^\top \lambda_0$. -/
theorem hasFDerivAt_microgridLagrangian_y (mg : ACMicrogrid V)
    (x : ACBusState V) (u : GenInput mg.net.genBuses) (y : mg.net.demBuses → ℝ)
    (lam0 : PhysConstraintIdx V mg.net.genBuses → ℝ) :
    HasFDerivAt (fun z ↦ mg.microgridLagrangian x u z lam0)
      (dotProductCLM (mg.mpccObjGradY x u - (mg.physConstraintJacY y)ᵀ *ᵥ lam0)) y := by
  have hE := hasFDerivAt_mpccObj_y mg x u y
  have hC : HasFDerivAt (fun z ↦ lam0 ⬝ᵥ mg.physConstraintVec x u z)
      (∑ idx : PhysConstraintIdx V mg.net.genBuses,
        lam0 idx • dotProductCLM fun k ↦ mg.physConstraintJacY y idx k) y :=
    HasFDerivAt.fun_sum (u := Finset.univ) fun idx _ ↦
      (hasFDerivAt_physConstraintVec_y mg x u y idx).const_smul (lam0 idx)
  refine (hE.sub hC).congr_fderiv ?_
  ext h
  change dotProductCLM (mg.mpccObjGradY x u) h -
    (∑ idx : PhysConstraintIdx V mg.net.genBuses,
      lam0 idx • dotProductCLM fun k ↦ mg.physConstraintJacY y idx k) h = _
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, dotProductCLM_apply, dotProduct, Pi.sub_apply, mulVec,
    transpose_apply, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Finset.sum_mul, sub_mul]
  congr 1
  refine Finset.sum_congr rfl fun idx _ ↦ by ring

private lemma dotProduct_physConstraintVec_eq (mg : ACMicrogrid V)
    (x : ACBusState V) (u : GenInput mg.net.genBuses) (y : mg.net.demBuses → ℝ)
    (lam0 : PhysConstraintIdx V mg.net.genBuses → ℝ) :
    lam0 ⬝ᵥ mg.physConstraintVec x u y =
      (∑ b : V,
        ((lam0 (Sum.inl (b, 0)) - lam0 (Sum.inr (Sum.inl (b, 0)))) *
            (mg.net.nodalActiveFlow x b - mg.pGenAtBus u b) +
          (lam0 (Sum.inl (b, 1)) - lam0 (Sum.inr (Sum.inl (b, 1)))) *
            (mg.net.nodalReactiveFlow x b - mg.qGenAtBus u b))) +
      (∑ k : mg.net.demBuses,
        ((lam0 (Sum.inl (k.1, 0)) - lam0 (Sum.inr (Sum.inl (k.1, 0)))) * mg.pDem k +
          (lam0 (Sum.inl (k.1, 1)) - lam0 (Sum.inr (Sum.inl (k.1, 1)))) * mg.qDem k) *
          y k ^ 2) +
      ((∑ p : V × Fin 2,
          lam0 (Sum.inr (Sum.inr (Sum.inl p))) * acBusStateEquiv V (mg.xLo - x) p) +
        (∑ p : V × Fin 2,
          lam0 (Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))) * acBusStateEquiv V (x - mg.xHi) p) +
        (∑ p : mg.net.genBuses × Fin 2,
          lam0 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p))))) *
            genInputEquiv mg.net.genBuses (mg.uLo - u) p) +
        (∑ p : mg.net.genBuses × Fin 2,
          lam0 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr p))))) *
            genInputEquiv mg.net.genBuses (u - mg.uHi) p)) := by
  simp only [dotProduct, Fintype.sum_sum_type]
  have hb1 : (∑ p : V × Fin 2,
      lam0 (Sum.inl p) * mg.physConstraintVec x u y (Sum.inl p)) +
      (∑ p : V × Fin 2,
        lam0 (Sum.inr (Sum.inl p)) * mg.physConstraintVec x u y (Sum.inr (Sum.inl p))) =
      (∑ b : V,
        ((lam0 (Sum.inl (b, 0)) - lam0 (Sum.inr (Sum.inl (b, 0)))) *
            (mg.net.nodalActiveFlow x b - mg.pGenAtBus u b) +
          (lam0 (Sum.inl (b, 1)) - lam0 (Sum.inr (Sum.inl (b, 1)))) *
            (mg.net.nodalReactiveFlow x b - mg.qGenAtBus u b))) +
      (∑ b : V,
        ((lam0 (Sum.inl (b, 0)) - lam0 (Sum.inr (Sum.inl (b, 0)))) * mg.pDemAtBus y b +
          (lam0 (Sum.inl (b, 1)) - lam0 (Sum.inr (Sum.inl (b, 1)))) * mg.qDemAtBus y b)) := by
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [physConstraintVec_inl, physConstraintVec_inr_inl, nodalPowerFlow_apply_zero,
      nodalPowerFlow_apply_one, netPowerSupply_apply_zero, netPowerSupply_apply_one,
      netActiveSupply_def, netReactiveSupply_def]
    ring
  have hd : (∑ b : V,
      ((lam0 (Sum.inl (b, 0)) - lam0 (Sum.inr (Sum.inl (b, 0)))) * mg.pDemAtBus y b +
        (lam0 (Sum.inl (b, 1)) - lam0 (Sum.inr (Sum.inl (b, 1)))) * mg.qDemAtBus y b)) =
      ∑ k : mg.net.demBuses,
        ((lam0 (Sum.inl (k.1, 0)) - lam0 (Sum.inr (Sum.inl (k.1, 0)))) * mg.pDem k +
          (lam0 (Sum.inl (k.1, 1)) - lam0 (Sum.inr (Sum.inl (k.1, 1)))) * mg.qDem k) *
          y k ^ 2 := by
    have hrew : (∑ b : V,
        ((lam0 (Sum.inl (b, 0)) - lam0 (Sum.inr (Sum.inl (b, 0)))) * mg.pDemAtBus y b +
          (lam0 (Sum.inl (b, 1)) - lam0 (Sum.inr (Sum.inl (b, 1)))) * mg.qDemAtBus y b)) =
        ∑ b : V, if hb : b ∈ mg.net.demBuses then
          ((lam0 (Sum.inl (b, 0)) - lam0 (Sum.inr (Sum.inl (b, 0)))) * mg.pDem ⟨b, hb⟩ +
            (lam0 (Sum.inl (b, 1)) - lam0 (Sum.inr (Sum.inl (b, 1)))) * mg.qDem ⟨b, hb⟩) *
            y ⟨b, hb⟩ ^ 2 else 0 := by
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases hb : b ∈ mg.net.demBuses
      · simp only [hb, ↓reduceDIte, pDemAtBus_def, qDemAtBus_def]; ring
      · simp [hb, pDemAtBus_def, qDemAtBus_def]
    rw [hrew, sum_dite_mem_eq_sum_coe mg.net.demBuses (fun k ↦
      ((lam0 (Sum.inl (k.1, 0)) - lam0 (Sum.inr (Sum.inl (k.1, 0)))) * mg.pDem k +
        (lam0 (Sum.inl (k.1, 1)) - lam0 (Sum.inr (Sum.inl (k.1, 1)))) * mg.qDem k) *
        y k ^ 2)]
  have htail :
      (∑ x_1 : V × Fin 2,
          lam0 (Sum.inr (Sum.inr (Sum.inl x_1))) *
            mg.physConstraintVec x u y (Sum.inr (Sum.inr (Sum.inl x_1)))) +
        ((∑ x_1 : V × Fin 2,
            lam0 (Sum.inr (Sum.inr (Sum.inr (Sum.inl x_1)))) *
              mg.physConstraintVec x u y (Sum.inr (Sum.inr (Sum.inr (Sum.inl x_1))))) +
          ((∑ x_1 : mg.net.genBuses × Fin 2,
              lam0 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl x_1))))) *
                mg.physConstraintVec x u y
                  (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl x_1)))))) +
            ∑ x_1 : mg.net.genBuses × Fin 2,
              lam0 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr x_1))))) *
                mg.physConstraintVec x u y
                  (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr x_1))))))) =
      (∑ p : V × Fin 2,
          lam0 (Sum.inr (Sum.inr (Sum.inl p))) * acBusStateEquiv V (mg.xLo - x) p) +
        (∑ p : V × Fin 2,
          lam0 (Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))) * acBusStateEquiv V (x - mg.xHi) p) +
        (∑ p : mg.net.genBuses × Fin 2,
          lam0 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p))))) *
            genInputEquiv mg.net.genBuses (mg.uLo - u) p) +
        (∑ p : mg.net.genBuses × Fin 2,
          lam0 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr p))))) *
            genInputEquiv mg.net.genBuses (u - mg.uHi) p) := by
    simp only [physConstraintVec_box_xLo, physConstraintVec_box_xHi,
      physConstraintVec_box_uLo, physConstraintVec_box_uHi, add_assoc]
  linarith [hb1, hd, htail]

/-- Exact second-order Taylor expansion of $\mathcal{L}_0(x, u, y, \lambda_0)$ around $\tilde{y}$:
because $E$ is linear in $y$ and $C$ is quadratic diagonal in $y$, the quadratic expansion with
Hessian $Q = \nabla_y^2 \mathcal{L}_0$ has zero remainder. -/
theorem microgridLagrangian_taylor_exact_y (mg : ACMicrogrid V)
    (x : ACBusState V) (u : GenInput mg.net.genBuses) (y yTilde : mg.net.demBuses → ℝ)
    (lam0 : PhysConstraintIdx V mg.net.genBuses → ℝ) :
    mg.microgridLagrangian x u y lam0 =
      mg.microgridLagrangian x u yTilde lam0 +
        (mg.mpccObjGradY x u - (mg.physConstraintJacY yTilde)ᵀ *ᵥ lam0) ⬝ᵥ (y - yTilde) +
        (1 / 2 : ℝ) * ((y - yTilde) ⬝ᵥ (mg.microgridHessianY lam0 *ᵥ (y - yTilde))) := by
  have hE : mg.mpccObj x u y - mg.mpccObj x u yTilde = mg.mpccObjGradY x u ⬝ᵥ (y - yTilde) := by
    simp only [mpccObj_def, mpccObjGradY_def, dotProduct, Pi.sub_apply,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hJac : ((mg.physConstraintJacY yTilde)ᵀ *ᵥ lam0) ⬝ᵥ (y - yTilde) =
      ∑ k : mg.net.demBuses,
        2 * yTilde k *
          ((lam0 (Sum.inl (k.1, 0)) - lam0 (Sum.inr (Sum.inl (k.1, 0)))) * mg.pDem k +
            (lam0 (Sum.inl (k.1, 1)) - lam0 (Sum.inr (Sum.inl (k.1, 1)))) * mg.qDem k) *
          (y k - yTilde k) := by
    simp only [dotProduct, mulVec, transpose_apply, Pi.sub_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hrow : (∑ idx : PhysConstraintIdx V mg.net.genBuses,
        mg.physConstraintJacY yTilde idx k * lam0 idx) =
        2 * yTilde k *
          ((lam0 (Sum.inl (k.1, 0)) - lam0 (Sum.inr (Sum.inl (k.1, 0)))) * mg.pDem k +
            (lam0 (Sum.inl (k.1, 1)) - lam0 (Sum.inr (Sum.inl (k.1, 1)))) * mg.qDem k) := by
      simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two,
        Finset.sum_add_distrib, physConstraintJacY_def, Matrix.of_apply, ↓reduceIte,
        one_ne_zero, zero_mul, Finset.sum_const_zero, add_zero]
      have hs1 : (∑ b : V, (if b = k.1 then 2 * yTilde k * mg.pDem k else 0) *
          lam0 (Sum.inl (b, 0))) = (2 * yTilde k * mg.pDem k) * lam0 (Sum.inl (k.1, 0)) := by
        rw [Finset.sum_eq_single k.1 (fun b _ hb ↦ by simp [hb])
          (fun h ↦ (h (Finset.mem_univ _)).elim)]
        simp
      have hs2 : (∑ b : V, (if b = k.1 then 2 * yTilde k * mg.qDem k else 0) *
          lam0 (Sum.inl (b, 1))) = (2 * yTilde k * mg.qDem k) * lam0 (Sum.inl (k.1, 1)) := by
        rw [Finset.sum_eq_single k.1 (fun b _ hb ↦ by simp [hb])
          (fun h ↦ (h (Finset.mem_univ _)).elim)]
        simp
      have hs3 : (∑ b : V, (if b = k.1 then -(2 * yTilde k * mg.pDem k) else 0) *
          lam0 (Sum.inr (Sum.inl (b, 0)))) =
          -(2 * yTilde k * mg.pDem k) * lam0 (Sum.inr (Sum.inl (k.1, 0))) := by
        rw [Finset.sum_eq_single k.1 (fun b _ hb ↦ by simp [hb])
          (fun h ↦ (h (Finset.mem_univ _)).elim)]
        simp
      have hs4 : (∑ b : V, (if b = k.1 then -(2 * yTilde k * mg.qDem k) else 0) *
          lam0 (Sum.inr (Sum.inl (b, 1)))) =
          -(2 * yTilde k * mg.qDem k) * lam0 (Sum.inr (Sum.inl (k.1, 1))) := by
        rw [Finset.sum_eq_single k.1 (fun b _ hb ↦ by simp [hb])
          (fun h ↦ (h (Finset.mem_univ _)).elim)]
        simp
      rw [hs1, hs2, hs3, hs4]
      ring
    rw [hrow]
  have hHess : (y - yTilde) ⬝ᵥ (mg.microgridHessianY lam0 *ᵥ (y - yTilde)) =
      ∑ k : mg.net.demBuses,
        (-2 * ((lam0 (Sum.inl (k.1, 0)) - lam0 (Sum.inr (Sum.inl (k.1, 0)))) * mg.pDem k +
          (lam0 (Sum.inl (k.1, 1)) - lam0 (Sum.inr (Sum.inl (k.1, 1)))) * mg.qDem k)) *
          (y k - yTilde k) ^ 2 := by
    simp only [dotProduct, mulVec, Pi.sub_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hrow : (∑ l : mg.net.demBuses, mg.microgridHessianY lam0 k l * (y l - yTilde l)) =
        (-2 * ((lam0 (Sum.inl (k.1, 0)) - lam0 (Sum.inr (Sum.inl (k.1, 0)))) * mg.pDem k +
          (lam0 (Sum.inl (k.1, 1)) - lam0 (Sum.inr (Sum.inl (k.1, 1)))) * mg.qDem k)) *
          (y k - yTilde k) := by
      rw [Finset.sum_eq_single k
        (fun l _ hl ↦ by simp [microgridHessianY_def, Ne.symm hl])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      simp [microgridHessianY_def]
    rw [hrow]
    ring
  have hCdiff : lam0 ⬝ᵥ mg.physConstraintVec x u y - lam0 ⬝ᵥ mg.physConstraintVec x u yTilde =
      ∑ k : mg.net.demBuses,
        ((lam0 (Sum.inl (k.1, 0)) - lam0 (Sum.inr (Sum.inl (k.1, 0)))) * mg.pDem k +
          (lam0 (Sum.inl (k.1, 1)) - lam0 (Sum.inr (Sum.inl (k.1, 1)))) * mg.qDem k) *
          (y k ^ 2 - yTilde k ^ 2) := by
    rw [dotProduct_physConstraintVec_eq mg x u y lam0,
      dotProduct_physConstraintVec_eq mg x u yTilde lam0]
    have hsub : ∀ a b₁ b₂ c : ℝ, (a + b₁ + c) - (a + b₂ + c) = b₁ - b₂ := fun _ _ _ _ ↦ by ring
    rw [hsub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hlin : (mg.mpccObjGradY x u - (mg.physConstraintJacY yTilde)ᵀ *ᵥ lam0) ⬝ᵥ (y - yTilde) =
      mg.mpccObjGradY x u ⬝ᵥ (y - yTilde) -
        ((mg.physConstraintJacY yTilde)ᵀ *ᵥ lam0) ⬝ᵥ (y - yTilde) := sub_dotProduct _ _ _
  have hquad : ((mg.physConstraintJacY yTilde)ᵀ *ᵥ lam0) ⬝ᵥ (y - yTilde) -
      (1 / 2 : ℝ) * ((y - yTilde) ⬝ᵥ (mg.microgridHessianY lam0 *ᵥ (y - yTilde))) =
      lam0 ⬝ᵥ mg.physConstraintVec x u y - lam0 ⬝ᵥ mg.physConstraintVec x u yTilde := by
    rw [hJac, hHess, hCdiff, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  simp only [microgridLagrangian_def]
  linarith [hE, hlin, hquad]

/-- Linearized physical constraint feasibility at `yTilde`: with negated Jacobian
$A = -\nabla_y C(\tilde{x}, \tilde{u}, \tilde{y})$ and right-hand side
$b = -C(\tilde{x}, \tilde{u}, \tilde{y})$, if $(\tilde{x}, \tilde{u}, \tilde{y})$ satisfies
$C(\tilde{x}, \tilde{u}, \tilde{y}) \le 0$ and $\tilde{y} \in [0, 1]^{\mathcal{D}}$, then
`yTilde` is feasible for the approximate BQP subproblem. -/
theorem isBQPFeasible_neg_jac_of_physConstraintVec_nonpos (mg : ACMicrogrid V)
    {x : ACBusState V} {u : GenInput mg.net.genBuses} {yTilde : mg.net.demBuses → ℝ}
    (hC : ∀ idx, mg.physConstraintVec x u yTilde idx ≤ 0)
    (hyBox : IsUnitBoxVec yTilde) :
    IsBQPFeasible (-mg.physConstraintJacY yTilde) (-mg.physConstraintVec x u yTilde)
      yTilde yTilde := by
  rw [isBQPFeasible_iff]
  refine ⟨fun idx ↦ ?_, hyBox⟩
  simp only [sub_self, mulVec_zero, Pi.neg_apply, Pi.zero_apply, add_zero, neg_nonneg]
  exact hC idx

/-- Sign-inversion counterexample for un-negated linearized constraints: with
$A = \nabla_y C(\tilde{x}, \tilde{u}, \tilde{y})$ and $b = C(\tilde{x}, \tilde{u}, \tilde{y})$
for $C(x, u, y) \le 0$, whenever any bus has strictly separated voltage bounds
$\underline{v}_{k_0} < \overline{v}_{k_0}$, the constraint $b + A(y - \tilde{y}) \ge 0$ is
infeasible for every vector `y`. -/
theorem not_isBQPFeasible_pos_jac_of_lt_bounds (mg : ACMicrogrid V)
    (x : ACBusState V) (u : GenInput mg.net.genBuses) (yTilde y : mg.net.demBuses → ℝ)
    (hlt : ∃ k₀ : V, mg.xLo.volt k₀ < mg.xHi.volt k₀) :
    ¬ IsBQPFeasible (mg.physConstraintJacY yTilde) (mg.physConstraintVec x u yTilde)
      yTilde y := by
  rw [isBQPFeasible_iff]
  rintro ⟨haff, -⟩
  obtain ⟨k₀, hk₀⟩ := hlt
  have h1 := haff (Sum.inr (Sum.inr (Sum.inl (k₀, 0))))
  have h2 := haff (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k₀, 0)))))
  have hj1 : (mg.physConstraintJacY yTilde *ᵥ (y - yTilde))
      (Sum.inr (Sum.inr (Sum.inl (k₀, 0)))) = 0 := by
    simp [physConstraintJacY_def, mulVec, dotProduct]
  have hj2 : (mg.physConstraintJacY yTilde *ᵥ (y - yTilde))
      (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k₀, 0))))) = 0 := by
    simp [physConstraintJacY_def, mulVec, dotProduct]
  rw [hj1, add_zero] at h1
  rw [hj2, add_zero] at h2
  simp only [physConstraintVec_box_xLo, physConstraintVec_box_xHi, acBusStateEquiv_apply,
    ↓reduceIte, volt_sub, Pi.sub_apply] at h1 h2
  linarith

end LagrangianAndDerivatives

end Papers.arxiv_2211_06135
